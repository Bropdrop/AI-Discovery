"""Repeat an unchanged v3 scanner under bounded Linux resource limits and freeze predictions."""
import argparse
from collections import Counter
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import resource
import signal
import statistics
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent.parent
MODULI = (2, 3, 4, 5, 8, 9)
ARITIES = (2, 3, 4, 5, 7, 8)
GRID = tuple((k, d, m) for k in ('fuss', 'shifted') for d in ARITIES for m in MODULI)
REPEATS = 3
ADDRESS_LIMIT = 512 * 1024**2
FILE_LIMIT = 128 * 1024**2
CPU_SECONDS = 120
WALL_SECONDS = 180

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def dump(path, value):
    path.write_text(json.dumps(value, sort_keys=True, ensure_ascii=False, indent=2)+'\n')

def verify_sources():
    for line in (ROOT/'manifests/engine.sha256').read_text().splitlines():
        actual, filename = line.split('  ',1)
        if digest(ROOT/filename) != actual:
            raise ValueError(f'Frozen v3 source differs at {filename}')

def input_hashes(catalog, seqroot):
    rows=json.loads(catalog.read_text())['rows']
    ids=sorted({r[0][-7:].upper() for r in rows if re.fullmatch('oeis-a[0-9]{6}',r[0])})
    if not ids:
        raise ValueError('Catalog has no scanner-readable OEIS IDs')
    hashes={f'seq/{s[:4]}/{s}.seq': digest(seqroot/s[:4]/(s+'.seq')) for s in ids}
    hashes['catalog.json']=digest(catalog)
    return ids,hashes

def child_limits(cpu):
    os.sched_setaffinity(0,{cpu})
    for kind,limit in [(resource.RLIMIT_AS,ADDRESS_LIMIT), (resource.RLIMIT_FSIZE,FILE_LIMIT),
                       (resource.RLIMIT_NOFILE,64), (resource.RLIMIT_CORE,0)]:
        resource.setrlimit(kind,(limit,limit))
    resource.setrlimit(resource.RLIMIT_CPU,(CPU_SECONDS,CPU_SECONDS+1))
    os.umask(0o077)

def run_once(catalog, seqroot, folder, cpu):
    folder.mkdir()
    args=[sys.executable, '-B', '-E', '-s', str(ROOT/'frozen/discover.py'),
          str(catalog),str(seqroot),str(folder)]
    with (folder/'stdout.txt').open('wb') as stdout, (folder/'stderr.txt').open('wb') as stderr:
        start=time.monotonic_ns()
        proc=subprocess.Popen(args,stdin=subprocess.DEVNULL,stdout=stdout,stderr=stderr,cwd=folder,
                              start_new_session=True,preexec_fn=lambda: child_limits(cpu))
        deadline=start+WALL_SECONDS*1_000_000_000
        timed_out=False
        while True:
            waited,status,usage=os.wait4(proc.pid,os.WNOHANG)
            if waited: break
            if time.monotonic_ns()>=deadline:
                timed_out=True
                os.killpg(proc.pid,signal.SIGKILL)
                _,status,usage=os.wait4(proc.pid,0)
                break
            time.sleep(0.001)
        end=time.monotonic_ns()
        proc.returncode=os.waitstatus_to_exitcode(status)
    return {'wall_ns':end-start,'user_seconds':usage.ru_utime,'system_seconds':usage.ru_stime,
            'peak_rss_kib':usage.ru_maxrss,'exit_code':proc.returncode,'wall_timeout':timed_out}

def cgroup_value(filename):
    p=Path('/sys/fs/cgroup')/filename
    return p.read_text().strip() if p.is_file() else None

def prediction_rows(ids, ledger, source_hashes):
    by_id={r['id']:r for r in ledger}
    if len(by_id)!=len(ledger) or not set(by_id)<=set(ids):
        raise ValueError('Unexpected or duplicated record in scanner output')
    result=[]
    for sid in ids:
        record=by_id.get(sid)
        forms=record['forms'] if record else []
        raw_hash=source_hashes[f'seq/{sid[:4]}/{sid}.seq']
        if record and record['sha256']!=raw_hash:
            raise ValueError(f'Data changed mid-scan at {sid}')
        sources={('qualified' if e['qualified_wording'] else 'name' if e['field']=='%N' else 'formula')
                 for f in forms for e in f['evidence']}
        source='name' if 'name' in sources else 'formula' if 'formula' in sources else 'qualified' if sources else 'none'
        indexed=[]
        for form in forms:
            choices={(k,d,m):v for k,d,m,v in form['models']}
            if set(choices)!=set(GRID):
                raise ValueError('Scanner grid differs from the preregistered grid')
            indexed.append(choices)
        outputs=[]
        for k,d,m in GRID:
            values=[f[(k,d,m)] for f in indexed]
            if not values: verdict='abstain'; witness=None
            elif not all(v==values[0] for v in values): verdict='ambiguous'; witness=None
            else:
                witness=values[0]
                verdict='equal' if witness is None else 'different'
            outputs.append([k,d,m,verdict,witness])
        result.append({'id':sid,'record_sha256':raw_hash,'source_scope':source,'forms':len(forms),'grid':outputs})
    return result

def run(catalog,seqroot,out):
    if out.exists(): raise FileExistsError(f'Output already exists: {out}')
    verify_sources()
    ids,hashes=input_hashes(catalog,seqroot)
    out.mkdir(parents=True)
    dump(out/'inputs.json',hashes)
    available=sorted(os.sched_getaffinity(0));cpu=available[0]
    metrics={'start_utc':datetime.now(timezone.utc).isoformat(),'python':sys.version,
             'system':platform.platform(),'cpu_architecture':platform.machine(),
             'available_cpus':available,'single_cpu_for_each_child':cpu,
             'cgroup_cpu_max':cgroup_value('cpu.max'),'cgroup_memory_max':cgroup_value('memory.max'),
             'limits':{'wall_seconds':WALL_SECONDS,'cpu_soft_seconds':CPU_SECONDS,
                       'cpu_hard_seconds':CPU_SECONDS+1,'address_space_bytes':ADDRESS_LIMIT,
                       'output_file_bytes':FILE_LIMIT,'file_descriptors':64},
             'repetitions':[]}
    for i in range(REPEATS):
        folder=out/f'run-{i+1}'
        info=run_once(catalog,seqroot,folder,cpu)
        metrics['repetitions'].append(info)
        dump(out/'resources.json',metrics)
        if info['exit_code']!=0:
            raise RuntimeError(f'Scanner did not complete run {i+1}. See resource and stderr records.')
        if i:
            for name in ('ledger.json','summary.json'):
                if digest(folder/name)!=digest(out/'run-1'/name): raise RuntimeError('Nondeterministic output')
    if input_hashes(catalog,seqroot)[1]!=hashes:raise RuntimeError('Input changed during the three runs')
    metrics['wall_median_ns']=statistics.median(r['wall_ns'] for r in metrics['repetitions'])
    metrics['wall_per_record_median_ns']=metrics['wall_median_ns']/len(ids)
    metrics['peak_rss_max_kib']=max(r['peak_rss_kib'] for r in metrics['repetitions'])
    metrics['end_utc']=datetime.now(timezone.utc).isoformat()
    dump(out/'resources.json',metrics)
    ledger=json.loads((out/'run-1'/'ledger.json').read_text())
    rows=prediction_rows(ids,ledger,hashes)
    dump(out/'predictions.json',rows)
    counts=Counter(v for r in rows for _,_,_,v,_ in r['grid'])
    lock={'input_manifest_sha256':digest(out/'inputs.json'),'records':len(rows),'possible_decisions':len(rows)*len(GRID),
          'prediction_counts':counts,'predictions_sha256':digest(out/'predictions.json'),
          'raw_ledger_sha256':digest(out/'run-1'/'ledger.json'),
          'raw_summary_sha256':digest(out/'run-1'/'summary.json'),'resources_sha256':digest(out/'resources.json')}
    dump(out/'freeze.json',lock)
    return lock

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('catalog',type=Path)
    p.add_argument('seqroot',type=Path);p.add_argument('output',type=Path)
    a=p.parse_args();print(json.dumps(run(a.catalog.resolve(),a.seqroot.resolve(),a.output.resolve()),indent=2))
