"""Project the frozen grid onto the independently preassigned case targets."""
import argparse
import json
from pathlib import Path
from run_blind import dump

def project(predictions,targets):
    by_id={r['id']:r for r in predictions}
    if set(by_id)!={r['id'] for r in targets}:raise ValueError('Missing or extra case in target specification')
    keys=set()
    result=[]
    for target in targets:
        sid=target['id'];key=(target['kind'],target['arity'],target['modulus'])
        if (sid,*key) in keys:raise ValueError('Duplicate target')
        keys.add((sid,*key))
        record=by_id[sid]
        matches=[r for r in record['grid'] if tuple(r[:3])==key]
        if len(matches)!=1:raise ValueError('Target is outside the frozen grid')
        status,witness=matches[0][3:]
        result.append({'id':sid,'kind':key[0],'arity':key[1],'modulus':key[2],
                       'prediction':status,'witness':witness,'source_scope':record['source_scope']})
    return sorted(result,key=lambda t:(t['id'],t['kind'],t['arity'],t['modulus']))

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for n in ('predictions','targets','output'):p.add_argument(n,type=Path)
    a=p.parse_args()
    if a.output.exists():raise FileExistsError(a.output)
    dump(a.output,project(json.loads(a.predictions.read_text()),json.loads(a.targets.read_text())))
