"""Replay the smooth conjecture as an independent goal on plain-text exports, with a dimensional control.

This is an optional independent check. Use the object directory
created by verify.py --objects after that command has completed.
The output directory must be new. No network access or package installation
is performed by this program. Use Python 3.9+ on macOS or Linux.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import subprocess
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
DECLS = ['PlainHaefliger.solution']
AXIOMS = ['propext', 'Classical.choice', 'Quot.sound']
COMPARE = ['con-leche', 'con-ron']
OTHERS = ['nanoda_bin', 'leanchecker', 'leanchecker-paranoid']
REV = '274ed6d67d9b226c557813b9ce437574cccdce11'
GOALS = """import PlainQuestion

/- The single comparison goal. This file is part of the challenge
project only. The proof in HTSmooth.lean is exported separately. -/
axiom PlainHaefliger.solution : PlainHaefliger.Question
"""

def digest(p):
    md = hashlib.sha256()
    with p.open('rb') as f:
        for b in iter(lambda: f.read(1<<20), b''):
            md.update(b)
    return md.hexdigest()

def require(flag, why):
    if not flag:
        raise RuntimeError(why)

COMPILER_REV = '3447a668783dbce1a8fdb97101dd067687b2b418'
CHECKER_REV = '6be762c4573d467cf3159beda61a8e74cc269a36'
EXPORTER_REV = 'b18d673bd29b476466a51a3be1012df2ed322b10'
LEAN4LEAN_REV = '0048ed71e784ecb5344de3c056cc415e8564f016'

def git_state(directory):
    def git(*args):
        return subprocess.check_output(['git','-C',directory,*args], text=True).strip()
    return {'head':git('rev-parse','HEAD'),
            'tracked_clean':not git('status','--porcelain','--untracked-files=no')}

def check_build(objects):
    src = sorted(ROOT.glob('*.lean'))
    names = {f.stem for f in src}
    actual = {p.stem for p in objects.glob('*.olean')}
    require('Goals' not in names and 'CoreGoals' not in names, 'Challenge module in the solution')
    require(names == actual, 'Use a dedicated --objects directory from a full clean build')
    require(not any(objects.glob('*/*.olean')), 'Unexpected nested modules')
    records = []
    h = hashlib.sha256()
    z = hashlib.sha256()
    for p in src:
        obj = objects/(p.stem+'.olean')
        require(obj.is_file() and not obj.is_symlink(), 'Missing or linked object '+p.stem)
        require(obj.stat().st_mtime_ns >= p.stat().st_mtime_ns, 'Older object '+p.stem)
        row = (p.name,digest(p),obj.name,digest(obj))
        for alg,n,d in [(h,row[0],row[1]),(z,row[2],row[3])]:
            alg.update(n.encode()+b'\0'+bytes.fromhex(d))
        records.append('\t'.join(row))
    return {'source_files':len(src),'source_sha256':h.hexdigest(),'objects_sha256':z.hexdigest()},records

def parse():
    p = argparse.ArgumentParser(description=__doc__)
    for opt in ['mathlib', 'objects', 'sysroot', 'exporter', 'checkers', 'out']:
        p.add_argument('--'+opt, required=True, type=Path)
    p.add_argument('--workers', type=int, default=2)
    p.add_argument('--lean4lean', type=Path, help='Optional matching executable for object replay')
    return p.parse_args()

def main():
    args = parse()
    require(args.workers > 0, 'Need a positive number of workers')
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    lib = args.mathlib.resolve()
    objects = args.objects.resolve()
    tool = args.sysroot.resolve()
    export = args.exporter.resolve()
    check = args.checkers.resolve()
    require(objects.is_dir() and (objects/'HTSmooth.olean').exists(), 'Missing proof objects')
    require((objects/'PlainQuestion.olean').exists(), 'Missing PlainQuestion.olean')
    require((objects/'PlainCompare.olean').exists(), 'Missing PlainCompare.olean')
    require(not (objects/'Goals.olean').exists(), 'Keep challenge and proof objects separate')
    print('Checking source and object inventories', flush=True)
    inventory,records = check_build(objects)
    (out/'inventory.tsv').write_text('source\tsourceSHA256\tobject\tobjectSHA256\n'+'\n'.join(records)+'\n')
    state = git_state(lib)
    require(state['tracked_clean'], 'Mathlib has tracked changes')
    head = state['head']
    require(head == REV, 'Mathlib revision mismatch')
    libs = [lib / '.lake/build/lib/lean']
    libs.extend(sorted((lib/'.lake/packages').glob('*/.lake/build/lib/lean')))
    if lib.parent.name == 'packages':
        libs.extend(sorted(p for p in lib.parent.glob('*/.lake/build/lib/lean') if p not in libs))
    env = dict(os.environ)
    env.pop('LEAN_PATH', None)
    env['LEAN_NUM_THREADS'] = str(args.workers)
    def setup(sysroot):
        return dict(env, LEAN_SYSROOT=str(sysroot),
                    PATH=str(sysroot/'bin')+os.pathsep+env['PATH'])
    outer = setup(check)
    build = setup(tool)
    build['LEAN_PATH'] = os.pathsep.join(map(str, [objects, *libs]))
    compiler = tool/'bin/lean'
    def version(sysroot):
        return subprocess.check_output([sysroot/'bin/lean','--version'],
                                       text=True, env=setup(sysroot)).strip()
    report = dict(lean=version(tool), checkers=version(check), mathlib=head,
                  os=platform.system(), arch=platform.machine(), workers=args.workers,
                  targets=DECLS, exporter_sha256=digest(export), tools={}, steps={},
                  status='started')
    require('version 4.34.0-rc1,' in report['lean'] and COMPILER_REV in report['lean'],
            'Unexpected project compiler')
    require('version 4.37.1,' in report['checkers'] and CHECKER_REV in report['checkers'],
            'Unexpected checker toolchain')
    report['inventory'] = inventory
    report['inventory_sha256'] = digest(out/'inventory.tsv')
    report['packages'] = {d.parents[3].name:git_state(d.parents[3]) for d in libs[1:]}
    report['exporter_source_revision_for_reproduction'] = EXPORTER_REV
    for name in COMPARE+OTHERS:
        report['tools'][name] = digest(check/'bin'/name)
    def save():
        (out/'results.json').write_text(json.dumps(report, indent=2, sort_keys=True)+'\n')
    save()
    def run(name, cmd, environment, cwd=out, target=None, expected=0, messages=()):
        print('Starting', name, flush=True)
        start = time.monotonic()
        path = out/(name+'.log')
        with path.open('xb') as log:
            if target is None:
                proc = subprocess.run(cmd, env=environment, cwd=cwd, stdout=log, stderr=log)
            else:
                with target.open('xb') as f:
                    proc = subprocess.run(cmd, env=environment, cwd=cwd, stdout=f, stderr=log)
        item = dict(exit=proc.returncode, seconds=round(time.monotonic()-start,2),
                    expected_exit=expected, log_sha256=digest(path))
        report['steps'][name] = item
        save()
        require(proc.returncode == expected, 'Unexpected exit status, see '+str(path))
        if messages:
            data = path.read_text(errors='replace')
            for token in messages:
                require(token in data, 'Missing evidence '+token+' in '+str(path))
        if target:
            with target.open('rb') as f:
                meta = json.loads(f.readline())['meta']
            require(meta['lean']['githash']==COMPILER_REV and meta['format']['version']=='3.1.0',
                    'Unexpected export format or compiler')
            require(meta['exporter']=={'name':'lean4export','version':'3.1.0'},
                    'Unexpected exporter metadata')
            item['header'] = meta
            item['export_bytes'] = target.stat().st_size
            item['export_sha256'] = digest(target)
        item['passed'] = True
        save()
        print('Pass', name, item['seconds'], 's',flush=True)

    # Build the question in isolation with no solution directory on the
    # search path. Only the one mathematical statement file is read here.
    claim = out/'claim'
    claim.mkdir()
    local = ['PlainQuestion']
    claim_env = dict(build, LEAN_PATH=os.pathsep.join(map(str, [claim,*libs])))
    for mod in local:
        path = ROOT/(mod+'.lean')
        (claim/path.name).write_bytes(path.read_bytes())
        run('claim-'+mod, [compiler, '-DwarningAsError=true', '-o', mod+'.olean', mod+'.lean'],
            claim_env, cwd=claim)
    (claim/'CoreGoals.lean').write_text(GOALS)
    run('goals', [compiler, '-DwarningAsError=true', '-o','CoreGoals.olean','CoreGoals.lean'],
        claim_env, cwd=claim)
    run('challenge', [export, 'CoreGoals', '--', *DECLS], claim_env, cwd=claim,
        target=out/'Challenge.ndjson')
    run('solution', [export,'HTSmooth','--',*DECLS], build, cwd=objects,
        target=out/'Solution.ndjson')

    # A strictly stronger bound under the original definition name.
    negative = out/'negative'
    negative.mkdir()
    original = (claim/'PlainQuestion.lean').read_text()
    require(original.count('i ≤ 2*n →') == 1, 'Expected exactly one dimension endpoint')
    changed = original.replace('i ≤ 2*n →', 'i ≤ 2*n+1 →')
    (negative/'PlainQuestion.lean').write_text(changed)
    for mod in ('CoreGoals',):
        f = mod+'.lean'
        (negative/f).write_bytes((claim/f).read_bytes())
    neg = dict(claim_env, LEAN_PATH=str(negative)+os.pathsep+claim_env['LEAN_PATH'])
    for mod in ['PlainQuestion','CoreGoals']:
        run('negative-'+mod, [compiler,'-DwarningAsError=true','-o',mod+'.olean',mod+'.lean'],
            neg,cwd=negative)
    run('negative-export', [export,'CoreGoals','--',*DECLS],
        neg,cwd=negative,target=negative/'Challenge.ndjson')
    with (out/'Challenge.ndjson').open('rb') as a, (negative/'Challenge.ndjson').open('rb') as b:
        from itertools import zip_longest
        report['control_lines_different'] = sum(x != y for x,y in zip_longest(a,b))
    require(report['control_lines_different'] > 0, 'Missing dimension change')
    report['changed_source'] = 'In PlainQuestion.lean let i range up to and including 2*n+1'
    save()

    for name in COMPARE:
        base = [check/'bin'/name, '--verified', '--jobs='+str(args.workers), '--compare']
        run(name, [*base, 'Challenge.ndjson', 'Solution.ndjson'], outer,
            messages=['accepted', '--verified', *(s+' justified by the solution' for s in DECLS)])
        run(name+'-negative', [*base, 'negative/Challenge.ndjson', 'Solution.ndjson'], outer,
            expected=1, messages=['PlainHaefliger.solution', 'PlainHaefliger.Question',
                                  'does not declare alike', '--verified'])

    config = dict(export_file_path='Solution.ndjson', num_threads=args.workers,
                  stack_size_bytes=134217728, permitted_axioms=AXIOMS,
                  unpermitted_axiom_hard_error=True, nat_extension=True, string_extension=True,
                  pp_declars=DECLS, pp_to_stdout=True, pp_options=dict(proofs=False, width=100),
                  print_success_message=True)
    (out/'nanoda.json').write_text(json.dumps(config, indent=2)+'\n')
    run('nanoda', [check/'bin/nanoda_bin', 'nanoda.json'], outer, messages=['with no errors'])
    for name in ['leanchecker','leanchecker-paranoid']:
        run(name, [check/'bin'/name, '--from-export', 'Solution.ndjson'], outer,
            messages=['kernel accepts the solution'])
    if args.lean4lean:
        exe = args.lean4lean.resolve()
        report['lean4lean_revision_for_reproduction'] = LEAN4LEAN_REV
        report['tools']['lean4lean'] = digest(exe)
        run('lean4lean', [exe,'--fresh','-v','HTSmooth'], build, cwd=objects)
    report['status'] = 'passed'
    save()
    print('PASS',out/'results.json')

if __name__ == '__main__':
    main()

