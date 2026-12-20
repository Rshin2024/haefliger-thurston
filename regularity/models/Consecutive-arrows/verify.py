"""Check the bare statement against an already built Regularity-Theorem-Lean tree.

With --exporter and --checkers, also compare a separate Mathlib-only challenge
and three altered versions. No remote requests or installation.
"""
from pathlib import Path
import argparse, hashlib, json, os, re, shutil, subprocess
root=Path(__file__).resolve().parent
names=["StandardGerms.unique","StandardGerms.inhabited","StandardGerms.criterion","StandardGerms.plane","StandardGerms.counterexample","StandardGerms.refutation","StandardGerms.exact_first","StandardGerms.exact_rank","StandardGerms.round"]
sources=['Question','Faces','Derivative','Answer','Exact']
mathrev='274ed6d67d9b226c557813b9ce437574cccdce11'
manifest_sha='65cdd1c3b3f356b1b99e15fc63df7b6ff1f0fbf16de1a37e87cf787b6c342309'
def require(ok,msg):
    if not ok:raise RuntimeError(msg)
def sha(p):
    h=hashlib.sha256()
    with p.open('rb') as f:
        for b in iter(lambda:f.read(1<<20),b''):h.update(b)
    return h.hexdigest()
def main():
    ap=argparse.ArgumentParser(description=__doc__)
    for opt in ('objects','mathlib','project','out'):
        ap.add_argument('--'+opt,type=Path,required=True)
    for opt in ('sysroot','exporter','checkers'):
        ap.add_argument('--'+opt,type=Path)
    ap.add_argument('--jobs',type=int,default=2)
    ap.add_argument('--fresh',action='store_true',help='Full fresh kernel replay on Bare.Exact')
    args=ap.parse_args()
    if bool(args.exporter)!=bool(args.checkers):ap.error('Set both --exporter and --checkers')
    if args.jobs<1:ap.error('Need at least one worker')
    out,math,obj,proj=(p.resolve() for p in [args.out,args.mathlib,args.objects,args.project])
    out.mkdir(exist_ok=False,parents=True)
    src=proj/'sources.json'
    require(sha(src)==manifest_sha,'Unexpected main project source snapshot')
    expected=json.loads(src.read_text())
    require(len(expected)==5481,'Missing core source files')
    require(not (obj/'Bare').exists() and not (obj/'Challenge.olean').exists(),'Keep the proof inputs separate')
    for mod,(lines,h) in expected.items():
        p=Path(mod.replace('.','/'))
        require(sha(proj/p.with_suffix('.lean'))==h and (obj/p.with_suffix('.olean')).is_file(),
                'Missing proof object or wrong source for '+mod)
    for p in [root/'Bare'/f'{s}.lean' for s in sources]:
        require(not re.search(r'^(?:axiom |import Challenge|unsafe )',p.read_text(),re.M),'Bad proof declaration')
    rev=subprocess.check_output(['git','-C',str(math),'rev-parse','HEAD'],text=True).strip()
    require(rev==mathrev, 'Unexpected Mathlib revision')
    tool=args.sysroot.resolve() if args.sysroot else Path(subprocess.check_output(['lean','--print-prefix'],text=True).strip())
    exe=tool/'bin/lean'
    libdirs=[math/'.lake/build/lib/lean',*sorted((math/'.lake/packages').glob('*/.lake/build/lib/lean'))]
    if math.parent.name=='packages':
        libdirs.extend(p for p in sorted(math.parent.glob('*/.lake/build/lib/lean')) if p not in libdirs)
    def env(home,paths):
        e=dict(os.environ,LEAN_NUM_THREADS=str(args.jobs),LEAN_SYSROOT=str(home),
               PATH=str(home/'bin')+os.pathsep+os.environ['PATH'])
        e.pop('LEAN_PATH',None)
        if paths:e['LEAN_PATH']=os.pathsep.join(map(str,paths))
        return e
    logdata=dict(sources=manifest_sha,mathlib=rev,targets=names,checks={},status='started')
    def save():
        (out/'record.json').write_text(json.dumps(logdata,indent=2)+'\n')
    def run(key,cmd,runenv,cwd,stream=None,exitcode=0,need=(),either=()):
        print('Running',key,flush=True)
        log=out/(key+'.log')
        with log.open('xb') as lg:
            if stream:
                with stream.open('xb') as dest:
                    proc=subprocess.run(cmd,cwd=cwd,env=runenv,stdout=dest,stderr=lg)
            else:proc=subprocess.run(cmd,cwd=cwd,env=runenv,stdout=lg,stderr=lg)
        data=log.read_text(errors='replace')
        require(proc.returncode==exitcode and all(x in data for x in need) and
                (not either or any(x in data for x in either)),
                'Failure in '+key+'\n'+data[-1250:])
        record=dict(exit=exitcode,log=sha(log))
        if stream:record['export']=sha(stream)
        logdata['checks'][key]=record
        save()
        return data
    result=out/'proof'
    (result/'Bare').mkdir(parents=True)
    build=env(tool,[result,obj,*libdirs])
    version=run('compiler',[exe,'--version'],build,result,need=['4.34.0-rc1','3447a668783dbce1a8fdb97101dd067687b2b418'])
    logdata['compiler']=version.strip()
    queries=[]
    for mod in sources:
        rel='Bare/'+mod
        file=root/(rel+'.lean')
        shutil.copyfile(file,result/(rel+'.lean'))
        data=run('proof-'+mod,[exe,'-DwarningAsError=true','-o',rel+'.olean',rel+'.lean'],build,result)
        queries+=re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",data)
    require({n for n,v in queries}==set(names+['StandardGerms.comparison']) and len(queries)==10,'Missing report')
    for k,v in queries:
        require(set(v.split(', '))<={'propext','Classical.choice','Quot.sound'},'Unexpected axiom '+k)
    if args.fresh:
        run('fresh',[tool/'bin/leanchecker','--fresh','-v','Bare.Exact'],build,result)
    if args.exporter:
        export=args.exporter.resolve()
        check=args.checkers.resolve()
        outer=env(check,[])
        logdata['checker']=run('checkers',[check/'bin/lean','--version'],outer,out,
            need=['4.37.1','6be762c4573d467cf3159beda61a8e74cc269a36']).strip()
        logdata['exporter']=sha(export)
        run('solution',[export,'Bare.Exact','--',*names],build,result,stream=out/'Solution.ndjson')
        question=(root/'Bare/Question.lean').read_text()
        claim=(root/'challenge/Challenge.lean').read_text()
        require(claim.count('\naxiom ')==len(names),'Challenge count')
        def modify(s,a,b,times=1):
            require(s.count(a)==times, 'Text to change was not unique')
            return s.replace(a,b)
        versions=[
            ('original',question,claim),
            ('degree',question,modify(claim,'Nontrivial (π_ 4 (Fiber D) x)','Nontrivial (π_ 3 (Fiber D) x)')),
            ('charts',modify(question,'ContDiffOn ℝ (r : ℕ∞ω)','ContDiffOn ℝ ((min r 1 : ℕ∞) : ℕ∞ω)',2),claim),
            ('faces',modify(question,'u i.succ * u i.castSucc','u i.castSucc * u i.succ'),claim)]
        for label,q,c in versions:
            if label in ('charts','faces'):
                require(q!=question and c==claim,'Change only the underlying model')
            folder=out/label
            (folder/'Bare').mkdir(parents=True)
            (folder/'Bare/Question.lean').write_text(q)
            (folder/'Challenge.lean').write_text(c)
            isolated=env(tool,[folder,*libdirs])
            for path in ('Bare/Question','Challenge'):
                run(label+'-'+Path(path).name,[exe,'-DwarningAsError=true','-o',path+'.olean',
                    path+'.lean'],isolated,folder)
            run(label+'-export',[export,'Challenge','--',*names],isolated,folder,
                stream=folder/'Challenge.ndjson')
        for name in ('con-leche','con-ron'):
            for label,_,_ in versions:
                ok=label=='original'
                expected=['--verified']
                if ok:expected+=['accepted',*(s+' justified by the solution' for s in names)]
                elif label=='degree':expected+=['StandardGerms.plane','has another type']
                else:expected+=['axiom StandardGerms.unique is not justified by the solution']
                variants=('does not declare alike','has another type') if label in ('charts','faces') else ()
                run(name+'-'+label,[check/'bin'/name,'--verified','--jobs='+str(args.jobs),'--compare',
                    label+'/Challenge.ndjson','Solution.ndjson'],outer,out,
                    exitcode=0 if ok else 1,need=expected,either=variants)
    logdata['status']='passed'
    save()
    print('PASS Bare.Exact, 10 axiom reports,',len(logdata['checks']),'successful checks')

if __name__=='__main__':main()
