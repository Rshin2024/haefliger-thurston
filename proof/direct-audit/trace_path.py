"""Validate and query the supplied declaration tables without Lean.

This checks recorded data. For an actual proof replay, see ../README.md.
Use a complete declaration name after --path. By default, the path uses
only references occurring in bodies and starts at the connectivity theorem.
"""
from pathlib import Path
import argparse
from collections import deque
import csv
import gzip
from hashlib import sha256
import json

HERE = Path(__file__).resolve().parent
STANDARD = {'propext','Classical.choice','Quot.sound'}

def require(ok, reason):
    if not ok:
        raise SystemExit(reason)

def digest(p):
    h = sha256()
    with p.open('rb') as f:
        for chunk in iter(lambda: f.read(1048576), b''):
            h.update(chunk)
    return h.hexdigest()

def records(p):
    reader = gzip.open if p.suffix == '.gz' else open
    with reader(p,'rt',encoding='utf-8',newline='') as f:
        yield from csv.DictReader(f,delimiter='\t',quoting=csv.QUOTE_NONE)

def ids(field):
    return tuple(int(k) for k in field.split(',') if k)

def walk(nodes, start, bodies):
    dist = {start:0}
    pred = {}
    queue = deque([start])
    while queue:
        u = queue.popleft()
        for kind,targets in nodes[u][3]:
            if bodies and kind!='body':
                continue
            for v in targets:
                if v in dist:
                    continue
                pred[v]=(u,kind)
                dist[v]=dist[u]+1
                queue.append(v)
    return dist,pred

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--report', type=Path, default=HERE/'verified')
    parser.add_argument('--path', help='show a shortest path to this declaration')
    parser.add_argument('--root', choices=['connectivity','extension'],default='connectivity')
    parser.add_argument('--all-edges',action='store_true',help='allow type and structural edges on the requested path')
    args=parser.parse_args()
    d=args.report
    for row in (d/'SHA256SUMS').read_text().splitlines():
        expected,k=row.split('  ',1)
        require(Path(k).name==k and digest(d/k)==expected, 'Report digest differs: '+k)
    report=json.loads((d/'summary.json').read_text(encoding='utf-8'))
    require(report['status']=='PASS' and report['kernel_trust_level']==0, 'Unexpected audit status')
    require(report['independent_fresh_environment_per_root'] and
            report['template_checks_at_import_and_replay'], 'Incomplete replay')
    inventory={r['source']:r for r in records(d/'sources.tsv')}
    src=HERE.parent
    require(set(inventory)=={p.name for p in src.glob('*.lean')}, 'Source file list differs')
    combined=sha256()
    for name in sorted(inventory, key=lambda s:Path(s).stem):
        actual=digest(src/name)
        require(inventory[name]['sourceSHA256']==actual, 'Source differs: '+name)
        combined.update(name.encode('utf-8')+b'\0'+bytes.fromhex(actual))
    require(combined.hexdigest()==report['project_source_tree_sha256']==
            '47186a975d1bbc02576a94bc504eab83513b15cf03159b29e20d1d50fbb0a268',
            'Tree digest mismatch')
    print('Matched',len(inventory),'source files.',flush=True)
    nodes=[]
    index={}
    modules={int(r['id']):r['module'] for r in records(d/'modules.tsv')}
    for r in records(d/'graph.tsv.gz'):
        k=int(r['id'])
        name=json.loads(r['name'])
        require(k==len(nodes) and name not in index, 'Duplicate or misplaced record')
        require(r['safety']=='safe','Unexpected safety category: '+name)
        parts=tuple((key,ids(r[field])) for key,field in (
            ('body','valueEdges'),('type','typeEdges'),('structure','extraEdges')))
        nodes.append((name,modules[int(r['moduleId'])],r['kind'],parts))
        index[name]=k
    require(len(nodes)==report['unique_replayed_nodes']==107009,'Wrong graph size')
    require(all(0<=v<len(nodes) for a in nodes for _,vs in a[3] for v in vs),'Edge out of range')
    rules=list(records(d/'endpoints.tsv'))
    require(len(rules)==2 and {x['flag'] for x in rules}=={'connectivity','extension'},'Expected two declarations')
    expected={'connectivity':('PlainHaefliger.solution','PlainHaefliger.Question'),
              'extension':('DirectQuestion.extend','DirectQuestion.Extension')}
    paths={}
    typed={}
    coverage={}
    for r in rules:
        key=r['flag']
        name=r['root']
        root=int(r['node'])
        require((name,r['question'])==expected[key] and nodes[root][0]==name,
                'Endpoint differs: '+key)
        require(nodes[root][2]=='theorem' and index[r['question']] in nodes[root][3][1][1],
                'Endpoint type differs in the graph')
        full=walk(nodes, root, False)
        body=walk(nodes, root, True)
        paths[key]=body
        typed[key]=full
        info=report['roots'][name]
        ax={nodes[v][0] for v in full[0] if nodes[v][2]=='axiom'}
        require(ax==STANDARD==set(info['axioms']), 'Unexpected axioms in '+key)
        require(len(full[0])==info['reachable'], 'Count differs for '+key)
        print(name,format(len(full[0]),','),'dependencies including itself. Axioms:',', '.join(sorted(ax)))
        for v in full[0]:
            coverage[v]='both' if v in coverage else key
    require(len(coverage)==len(nodes),'Unreachable graph records')
    seen=set()
    for entry in records(d/'owners.tsv.gz'):
        v=int(entry['node'])
        require(v not in seen and 0 <= v < len(nodes), 'Repeated or invalid owner record')
        seen.add(v)
        name,mod,kind,_=nodes[v]
        require((entry['name'],entry['module'],entry['kind'],entry['reached'])==
                (name,mod,kind,coverage[v]), 'Unexpected owner or closure for '+name)
    require(len(seen)==len(nodes),'Missing owner records')
    count=0
    seen=set()
    for r in records(d/'checkpoints.tsv'):
        key,v=r['flag'],int(r['node'])
        require((key,v) not in seen and r['root']==expected[key][0],'Repeated or invalid checkpoint')
        seen.add((key,v))
        require(paths[key][0][v]==int(r['bodyHops']) and
                (r['name'],r['module'])==nodes[v][:2],'Missing body path')
        count+=1
    require(count==sum(len(a) for a in report['body_path_checkpoints'].values()),
            'Missing checkpoint')
    print('Checked',len(nodes),'distinct records and',count,'body paths.')
    print('Report and source check only. Rebuilding or replaying the proof is a separate step.')
    if args.path:
        require(args.path in index,'No such name in either recorded closure.')
        v=index[args.path]
        hops,prev=(typed if args.all_edges else paths)[args.root]
        require(v in hops,'No such route. See --root and --all-edges.')
        lines=[]
        while v in prev:
            before,tag=prev[v]
            lines.append('  --'+tag+'--> '+nodes[v][0]+'     ('+nodes[v][1]+')')
            v=before
        print(nodes[v][0]+'     ('+nodes[v][1]+')')
        for line in reversed(lines):
            print(line)

if __name__=='__main__':
    main()
