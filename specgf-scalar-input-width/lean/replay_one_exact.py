#!/usr/bin/env python3
"""Replay one frozen repository module, then inspect axiom closure of each imported theorem.
Python >=3.11, Lean 4.28.0. Output directory is per snapshot AND Lake package.
Supply the same, pinned Mathlib search path that 'lake env printenv LEAN_PATH' provides.
No network, source rewriting, in-tree olean reuse, or grade inferred from grep.
"""
from pathlib import Path
import argparse, hashlib, json, os, re, subprocess, sys, time, tomllib
AXIOM_TEMPLATE="import __TARGET__\nimport Lean\nimport Lean.Util.CollectAxioms\nopen Lean Elab Command\nrun_cmd do\n  let env ← getEnv\n  let some idx := env.getModuleIdx? `__TARGET__ | throwError \"target module is not imported\"\n  for (n, i) in env.const2ModIdx.toList do\n    if i == idx then\n      if let some (.thmInfo _) := env.find? n then\n        let ax ← Lean.collectAxioms n\n        logInfo m!\"AUDIT_AXIOMS|{n}|{String.intercalate \",\" (ax.toList.map toString)}\"\n"
AP=argparse.ArgumentParser()
for arg in ('lean-bin','source-root','out','module','git-blob','deps'):
    AP.add_argument('--'+arg, required=True)
a=AP.parse_args()
root=Path(a.source_root).resolve(); out=Path(a.out).resolve(); tools=Path(a.lean_bin).resolve()
mod=a.module
if not re.fullmatch(r'[A-Za-z_][A-Za-z0-9_]*(\.[A-Za-z_][A-Za-z0-9_]*)*',mod): sys.exit('bad module name')
suffix=Path(*mod.split('.')); src=root/suffix.with_suffix('.lean')
b=src.read_bytes()
sha=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
assert sha==a.git_blob,(sha,a.git_blob)
out.mkdir(parents=True,exist_ok=True); ol=out/'olean'/suffix.with_suffix('.olean'); ol.parent.mkdir(parents=True,exist_ok=True)
work=out/'logs'/suffix; work.mkdir(parents=True,exist_ok=True)
env=dict(os.environ,PATH=str(tools)+os.pathsep+os.environ['PATH'],LEAN_PATH=str(out/'olean')+os.pathsep+a.deps)
def run(cmd,log):
    start=time.time()
    with (work/(log+'.log')).open('wb') as f:
        r=subprocess.run([str(s) for s in cmd],cwd=root,env=env,stdout=f,stderr=subprocess.STDOUT,check=False)
    return {'exit':r.returncode,'seconds':round(time.time()-start,3)}
def save():
    (work/'result.json').write_text(json.dumps(res,ensure_ascii=False,indent=2)+'\n')
    print(json.dumps(res,ensure_ascii=False),flush=True)
ver=subprocess.check_output([str(tools/'lean'),'--version'],env=env,text=True).strip()
if '(version 4.28.0,' not in ver: sys.exit('wrong Lean version: '+ver)
res={'module':mod,'source_git_blob':sha,'source_sha256':hashlib.sha256(b).hexdigest(),'source_bytes':len(b),'lean':ver}
options=tomllib.loads((root/'lakefile.toml').read_text())['leanOptions']
def flat_options(d, prefix=''):
    for k,v in d.items():
        key=(prefix+'.'+k) if prefix else k
        if isinstance(v,dict): yield from flat_options(v,key)
        else: yield key,v
args=['-D'+key+'='+(str(v).lower() if isinstance(v,bool) else str(v)) for key,v in flat_options(options)]
res['leanOptions']=args
res['elaboration']=run([tools/'lean','--root='+str(root),*args,'-o',ol,src],'elaboration')
if res['elaboration']['exit'] or not ol.is_file(): save(); sys.exit(1)
res['olean_sha256']=hashlib.sha256(ol.read_bytes()).hexdigest()
kd=work/'ExactReplay.lean'
kd.write_text('import LeanChecker\nopen Lean\n#eval do\n  initSearchPath (← findSysroot)\n  replayFromImports `'+mod+'\n  IO.println "verified exact-module replayFromImports: '+mod+'"\n')
res['recheck_from_imports']=run([tools/'lean',kd],'kernel')
res['kernel_mode']='single target; direct official LeanChecker.replayFromImports (same core function as CLI default, without including all prefix-matching child targets concurrently)'
if res['recheck_from_imports']['exit']: save(); sys.exit(2)
audit=(work/'AuditFrozenModule.lean')
audit.write_text(AXIOM_TEMPLATE.replace('__TARGET__',mod),encoding='utf-8')
res['axiom_run']=run([tools/'lean',audit],'axioms')
log=(work/'axioms.log').read_text(errors='replace')
rows=[]
for match in re.finditer(r'AUDIT_AXIOMS\|([^|\r\n]+)\|([^\r\n]*)',log):
    name,ax=match.groups(); axioms=sorted(t for t in ax.split(',') if t)
    rows.append({'name':name,'axioms':axioms,'other':sorted(set(axioms)-{'propext','Classical.choice','Quot.sound'})})
rows.sort(key=lambda r:r['name'])
(work/'theorem-axioms.json').write_text(json.dumps(rows,ensure_ascii=False,indent=2)+'\n')
res['imported_theorems']=len(rows); res['sorryAx']=[r['name'] for r in rows if 'sorryAx' in r['axioms']]
res['additional_axioms']={r['name']:r['other'] for r in rows if r['other']}
res['audit_scope']='imported .thmInfo constants owned by exact module, including generated/private if present; counts need not equal text theorem lines'
save(); sys.exit(3 if res['axiom_run']['exit'] else (4 if res['additional_axioms'] else 0))

