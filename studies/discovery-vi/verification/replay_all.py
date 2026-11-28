"""Build fresh Lean objects for Discovery VI and its complete release baseline, audit, then replay."""
import argparse
import concurrent.futures
import graphlib
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile


COMPILER_BUILD = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
IMPORT = re.compile(r"^(?:(?:public|meta|private)\s+)*import\s+([\w.]+)", re.MULTILINE)
FORBIDDEN = re.compile(r"\b(?:sorry|admit|axiom|native_decide)\b")


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(cmd, cwd, env):
    p = subprocess.run([str(x) for x in cmd],cwd=cwd,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    if p.returncode:
        raise RuntimeError(f"{Path(cmd[0]).name} failed ({p.returncode})\n{p.stdout.rstrip()}")
    return p.stdout.rstrip()


def report(line):
    print(line,flush=True)


def discover(repo):
    studies = repo/"studies"
    legacy = studies/"governed-discovery"
    v = studies/"discovery-v"
    vi = studies/"discovery-vi"
    catalog = v/"catalog"
    baseline = [legacy/"lean", studies/"discovery-iv/lean", v/"lean", catalog/"lean",catalog/"generated"]
    files = {}
    groups = {}
    for source in [*baseline,vi/"lean",vi/"blind/generated"]:
        if not source.is_dir() and source != vi/"blind/generated":
            raise ValueError(f"Missing required source directory: {source.relative_to(repo)}")
        for f in sorted(source.glob("*.lean")):
            # Same collision policy as Discovery V's replay_all.py.
            if source==catalog/"lean" and (catalog/"generated"/f.name).is_file():
                continue
            if f.stem in files:
                raise ValueError(f"Duplicate module {f.stem}: {f.relative_to(repo)}, {files[f.stem].relative_to(repo)}")
            files[f.stem]=f
            groups[f.stem]="baseline" if source in baseline else "vi_research" if source==vi/"lean" else "vi_blind"
    if sum(g=="baseline" for g in groups.values())!=143:
        raise ValueError("Expected the 143-module published V baseline after its one directory-precedence rule")
    return files, groups


def choose(files, requested):
    imports = {m:sorted(set(IMPORT.findall(f.read_text()))) for m,f in files.items()}
    graph = {m:[i for i in imports[m] if i in files] for m in sorted(files)}
    missing=set(requested)-files.keys()
    if missing:raise ValueError("Unknown requested modules: "+", ".join(sorted(missing)))
    selected=set()
    todo=list(requested or files)
    while todo:
        node=todo.pop()
        if node not in selected:
            selected.add(node);todo.extend(graph[node])
    graph={m:graph[m] for m in sorted(selected)}
    order=tuple(graphlib.TopologicalSorter(graph).static_order())
    external=sorted({i for m in selected for i in imports[m] if i not in files})
    return graph,order,external


def pinned_environment(project,base,bin_dir):
    env=dict(os.environ)
    if bin_dir:
        env["PATH"]=str(bin_dir.resolve())+os.pathsep+env["PATH"]
    # Lake supplies the pinned dependency search path; remove accidental project overlays from the caller.
    env.pop("LEAN_PATH",None)
    version=run(["lean","--version"],project,env)
    version_pin=(base/"dependencies/lean-toolchain").read_text().strip().rsplit(":",1)[-1].lstrip("v")
    if not re.search(r"version "+re.escape(version_pin)+r"[, )]",version) or COMPILER_BUILD not in version:
        raise ValueError(f"Unexpected compiler: {version}")
    report(version)
    # The optional launcher may be an elan shim. Pin the actual companion binaries after resolving Lean.
    prefix=Path(run(["lean","--print-prefix"],project,env)).resolve()
    if not all((prefix/"bin"/exe).is_file() for exe in ("lean","leanchecker","lake")):
        raise ValueError("Pinned compiler installation lacks leanchecker or lake")
    env["PATH"]=str(prefix/"bin")+os.pathsep+env["PATH"]
    for pin in json.loads((base/"dependencies/pins.json").read_text()):
        checkout=project if pin["name"]=="formal-conjectures" else project/".lake/packages"/pin["name"]
        got=run(["git","rev-parse","HEAD"],checkout,env)
        if got!=pin["commit"]:
            raise ValueError(f"Dependency {pin['name']}: expected {pin['commit']}, found {got}")
        run(["git","diff","--quiet","HEAD","--"],checkout,env)
        report(f"pin {pin['name']} {got}")
    lake_paths=run(["lake","env","printenv","LEAN_PATH"],project,env)
    libs=[(project/x).resolve() for x in lake_paths.split(os.pathsep) if x]
    libdir=prefix/"lib/lean"
    return env,libs,libdir


def scheduled_build(graph,order,jobs,compile_one):
    """Only release a module after every local import has succeeded; print results in fixed order."""
    topo=graphlib.TopologicalSorter(graph);topo.prepare()
    ready=[];running={};output={};next_row=0
    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
        while topo.is_active():
            ready.extend(topo.get_ready());ready.sort()
            while ready and len(running)<jobs:
                m=ready.pop(0);running[pool.submit(compile_one,m)]=m
            done,_=concurrent.futures.wait(running,return_when=concurrent.futures.FIRST_COMPLETED)
            for future in sorted(done,key=running.get):
                m=running.pop(future)
                try:output[m]=future.result()
                except Exception as e:
                    for pending in running:pending.cancel()
                    raise RuntimeError(f"Compiling {m}: {e}") from e
                topo.done(m)
            while next_row<len(order) and order[next_row] in output:
                report(output.pop(order[next_row]));next_row+=1


def verify(a):
    repo=a.repo.resolve()
    project=a.project.resolve()
    base=repo/"studies/governed-discovery";vi=repo/"studies/discovery-vi"
    files,groups=discover(repo)
    graph,order,external=choose(files,a.only)
    blind_count=sum(g=="vi_blind" for g in groups.values())
    if a.require_blind and not blind_count:raise ValueError("No VI blind-generated modules are staged")
    counts={g:sum(v==g for v in groups.values()) for g in ("baseline","vi_research","vi_blind")}
    mode="selected closure" if a.only else "all staged sources"
    report(f"Inventory: {counts['baseline']} baseline, {counts['vi_research']} VI research, {counts['vi_blind']} VI blind; {mode}: {len(order)}")
    env,libs,libdir=pinned_environment(project,base,a.lean_bin)
    # Every run receives a new object directory and overlay, including selected runs.
    with tempfile.TemporaryDirectory(prefix="discovery-vi-replay-") as temp:
        work=Path(temp);source=work/"source";objects=work/"objects";overlay=work/"overlay"
        source.mkdir();objects.mkdir()
        hashes={m:digest(f) for m,f in files.items()}
        for m in sorted(files):
            raw=files[m].read_text()
            token=FORBIDDEN.search(raw)
            if token:raise ValueError(f"Forbidden token {token.group()} in {m}.lean")
            if m in graph:
                shutil.copyfile(files[m],source/files[m].name)
                if digest(source/files[m].name)!=hashes[m]:raise RuntimeError(f"Source changed during staging: {m}")
        report(f"Source scan passed for {len(files)} staged modules.")
        mathlib=[m for m in external if m.startswith("Mathlib.")]
        if mathlib:
            message=run([sys.executable,vi/"verification/prepare_overlay.py","--project",project,"--overlay",overlay,*mathlib],repo,env)
            report(f"Mathlib overlay checked {len(mathlib)} direct imports.")
            if message:report(message)
        for m in external:
            relative=Path(*m.split(".")).with_suffix(".olean")
            if not any((p/relative).is_file() for p in [overlay,*libs,libdir]):
                raise ValueError(f"Required external import unavailable after overlay preparation: {m}. Restore/build the pinned dependencies.")
        obj_env=dict(env,LEAN_PATH=os.pathsep.join(map(str,[objects,overlay,*libs])))
        def compile_one(m):
            out=run(["lean","-j1","-DwarningAsError=true","-o",objects/(m+".olean"),m+".lean"],source,obj_env)
            return f"{hashes[m]} {m}.lean\ncompile {m} "+str(files[m].relative_to(repo))+(("\n"+out) if out else "")
        scheduled_build(graph,order,a.jobs,compile_one)

        verifier=base/"verify.py"
        spec=importlib.util.spec_from_file_location("baseline_lean_audit",verifier)
        audit_helper=importlib.util.module_from_spec(spec);spec.loader.exec_module(audit_helper)
        audit=source/"AuditDiscoveryVI.lean"
        if audit.stem in files:raise ValueError("Audit module name collision")
        audit_helper.write_audit(audit,list(order))
        audited=run(["lean","-j1","-DwarningAsError=true",audit.name],source,obj_env);report(audited)
        reviewed=set(re.findall(r"^(\w+) \| \S+ \| #\[",audited,re.MULTILINE))
        if reviewed!=set(order):raise RuntimeError("Axiom audit did not cover all compiled modules")
        def replay(m):
            return run(["leanchecker","-v",m],source,obj_env)
        # All local oleans exist; independent leanchecker jobs only read these objects.
        with concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs) as pool:
            for m,result in zip(order,pool.map(replay,order)):
                if f"replaying {m}" not in result.splitlines():raise RuntimeError(f"No kernel replay evidence for {m}")
                report(result)
        after,groups_after=discover(repo)
        if groups_after!=groups or {m:digest(f) for m,f in after.items()}!=hashes:
            raise RuntimeError("The research source set changed during verification")
    report(f"PASS | {len(order)} modules independently replayed")


def default_repo():
    for p in Path(__file__).resolve().parents:
        if (p/"studies/governed-discovery/verify.py").is_file():return p
    return None

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--repo",type=Path,default=default_repo(),help="Package root; automatically found when installed inside the study")
    p.add_argument("--project",type=Path,required=True,help="Pinned local formal-conjectures checkout and dependencies")
    p.add_argument("--lean-bin",type=Path,help="Pinned Lean toolchain bin/; otherwise use PATH")
    p.add_argument("--jobs",type=int,choices=(1,2,3),default=2)
    p.add_argument("--only",nargs="+",default=[],metavar="MODULE",help="Compile/replay only the selected modules and all local dependencies; scan full source set")
    p.add_argument("--require-blind",action="store_true",help="For final release, require VI blind-generated Lean to be staged")
    a=p.parse_args()
    if a.repo is None:p.error("--repo is required outside the package")
    try:verify(a)
    except (ValueError,RuntimeError,OSError,graphlib.CycleError) as e:p.exit(1,f"FAILED: {e}\n")
