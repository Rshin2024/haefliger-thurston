"""Check this source distribution and its saved evidence, without running Lean.

Run python3 -B audit_files.py immediately after unpacking. This integrity
check complements the source rebuild and does not replay a proof.
"""
from pathlib import Path
from hashlib import sha256
import json
import re
import runpy

proj = Path(__file__).resolve().parent

def require(expr, explanation):
    if not expr:
        raise RuntimeError(explanation)

def digest(file):
    return sha256(file.read_bytes()).hexdigest()

def raw_file(relative):
    f = proj / relative
    require(f.resolve().is_relative_to(proj) and f.is_file() and not f.is_symlink(),
            "Missing or indirect file " + str(relative))
    return f

def audit():
    signed = {}
    for line in raw_file("SHA256SUMS").read_text().splitlines():
        h, rel = line.split('  ',1)
        require(rel not in signed, 'Repeated manifest item '+rel)
        require(digest(raw_file(rel)) == h, 'Changed file '+rel)
        signed[rel] = h
    print("Content matches the supplied manifest for",len(signed),"files.")
    inv = json.loads(raw_file("sources.json").read_text())
    require(len(inv) == 5481, "Expected 5481 modules")
    dependencies = {}
    verified = set()
    for m,(lines,h) in inv.items():
        p = m.replace('.', '/')+'.lean'
        f = raw_file(p)
        require(signed[p] == h and len(f.read_text().splitlines())==lines,'Source count or digest for '+m)
        deps = re.findall(r'^(?:(?:public|meta) )?import ([\w.]+)',f.read_text(),re.M)
        dependencies[m] = []
        for d in deps:
            if d in inv:
                dependencies[m].append(d)
            else:
                require(d.split('.')[0] in {'Lean','Mathlib','Batteries','Aesop','Std','Qq','Init'}, 'Unknown external module '+d)
    def visit(module):
        if module in verified: return
        for dep in dependencies[module]:visit(dep)
        verified.add(module)
    visit("Result.Exact")
    require(verified==set(inv), "The manifest does not match the entry point")
    print(len(verified),"modules in the closure of Result.Exact.")
    origins = json.loads(raw_file("provenance.json").read_text())
    require(sorted(k for p,t in origins.items() if p.endswith("_sha256") for k in t)==sorted(inv), "Source coverage")
    changed = 0
    def match_original(m,h,ns):
        data = raw_file(m.replace('.','/')+'.lean').read_text()
        for old,new in ns.items():
            data = data.replace(new,old)
        require(sha256(data.encode()).hexdigest()==h, 'Origin mismatch '+m)
    for m,h in origins["finite_original_sha256"].items():
        match_original(m,h,origins["finite_namespace_substitution"])
        changed += h != inv[m][1]
    for section in ['smooth_original_sha256','uniform_sha256']:
        for m,h in origins[section].items():
            match_original(m,h,{})
    require(changed == origins["finite_changed_files"] == 986, "Namespace isolation count")
    print("Verified the original source digests for all three components.")
    text = raw_file("evidence/rebuild.log").read_text()
    require("Fresh replay passed" in text and "PASS (5481 modules, 441 queried theorems," in text,
            "Incomplete recorded proof replay")
    dir = Path("evidence/independent")
    record=json.loads(raw_file(dir/'results.json').read_text())
    challenge=runpy.run_path(str(raw_file('independent/crosscheck.py')))
    require(record['status']=='passed' and record['targets']==challenge['DECLS'] and len(record['targets'])==38,'Mismatch in target list')
    require(record['inventory_sha256']==digest(raw_file(dir/'inventory.tsv')),'Changed build inventory')
    rows = raw_file(dir/'inventory.tsv').read_text().splitlines()[1:]
    require(len(rows)==len(inv),'Object count disagreement')
    for row in rows:
        source, h, obj, object_hash = row.split('\t')
        require(h==signed[source] and obj==source[:-5]+'.olean' and len(object_hash)==64, 'Build inventory mismatch '+source)
    steps=record['steps']
    for name in ['con-leche','con-ron']:
        require(steps[name]['exit']==0 and steps[name+'-negative']['exit']==1
                and steps[name+'-wrong-order']['exit']==1
                and steps[name+'-wrong-threshold']['exit']==1
                and steps[name+'-wrong-dimension']['exit']==1
                and steps[name+'-wrong-word']['exit']==1,'Incorrect comparison controls')
    for name in ['leanchecker','leanchecker-paranoid','nanoda','lean4lean']:
        require(steps[name]['exit']==0,'Missing successful '+name+' check')
    for name,item in steps.items():
        require(item['passed'] and item['exit']==item['expected_exit'],'Evidence failure '+name)
        file=dir/(name+'.log')
        if (proj/file).is_file():
            require(item['log_sha256']==digest(raw_file(file)), 'Bad stored log for '+name)
        else:
            require((proj/(dir/(name+'.tail'))).is_file(), 'Missing stored log excerpt '+name)
    print("The reports record all 38 statements and 5 negative controls in each comparator.")
    print("PASS. Run verify.py for a new proof check.")
if __name__=='__main__':
    audit()
