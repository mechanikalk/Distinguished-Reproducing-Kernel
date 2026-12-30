"""Read source files and archived tables only. No compiler or shell processes."""
from collections import Counter
import csv
import gzip
import json
import re
import argparse

from prepare import HERE, LEGACY, declarations, inventory, prepare, require, sha
from finite_check import run

OLD=HERE.parents[1]/'work-intrinsic-return-row-orbit'
GRAPH=OLD/'history/selected-graph.tsv.gz'
ROOTS=OLD/'history/selected.tsv.gz'
TARGETS=LEGACY.parent/'targets.json'
PIN={
    GRAPH:'2d0b9f7b41e1704dd3316c8ee007bba84294163c196f83c0292b9f24f4f6a6d3',
    ROOTS:'f6fffaf4f37c7af460948d29fd117e3ea8e9c7de2a98560800ee044e06b1df92',
    TARGETS:'a88827e89cdc5707a85f915be48764897ac0a2fc31de98e643696af8202f943d',
    LEGACY:'cd4afad5adf467625c5295358e3a59687e6c4251c22d48bd0835eb9c42766dfb',
}

def read_graph(path):
    with gzip.open(path,'rt',encoding='utf8') as f:
        for line in f:
            yield line.rstrip('\n').split('\t')

def history(source):
    """Identify the archived dependencies reached from each original type."""
    for path,digest in PIN.items():
        require(sha(path.read_bytes())==digest,'Changed archive '+path.name)
    graph={n:(m,a,d.split()) for n,m,a,d in read_graph(GRAPH)}
    roots={n:set(d.split()) for n,k,d in read_graph(ROOTS) if k=='other'}
    def reach(todo):
        todo=list(todo)
        seen=set()
        while todo:
            name=todo.pop()
            if name not in seen:
                seen.add(name)
                todo.extend(graph[name][2])
        return seen
    explicit=declarations(source)
    ctors={}
    lines=source.splitlines()
    for name,(i,kind,_) in explicit.items():
        if kind=='inductive':
            for j in range(i,len(lines)):
                if not lines[j].startswith('  '):break
                m=re.match(r'  \| (\w+)',lines[j])
                if m:ctors[name+'.'+m[1]]=j+1
    ref=json.loads(TARGETS.read_text())
    require(len(ref)==2 and set(roots)=={r[0] for r in ref},'root mismatch')
    for name,local,expr in ref:
        require(local in explicit and explicit[local][1]=='def',local)
        require(set(re.findall(r'Lean.Expr.const [`]([\w.]+)',expr))==roots[name],name)
    with (OLD/'historical.tsv').open() as f:
        prior={r['name']:r for r in csv.DictReader(f,delimiter='\t') if r['name'] in roots}
    for n in roots:
        r=prior[n]
        require(r['prior_class']=='open_search' and r['checked_type_axioms']=='none' and
                r['historical_proof_axioms']=='Classical.choice,Quot.sound,propext',n)
    a,b=[reach(roots['Concise.ConstructiveScope.'+k]) for k in ('complete','derivation')]
    names=a|b
    require((len(a),len(b),len(names))==(423,429,438),'type graph changed')
    require({n for n in names if graph[n][0].startswith('Mathlib.')}=={'Function.update'},'Mathlib')
    def classify(n,m):
        if m.startswith('Init.'):return 'Init',''
        if n=='Function.update':return 'local replacement',explicit[n][0]
        if n in explicit:return 'explicit name',explicit[n][0]
        if n in ctors:return 'constructor name',ctors[n]
        if n.startswith('_private.') and n.endswith('.closedCase'):
            return 'private name',explicit['Concise.ConstructiveTraceChecker.closedCase'][0]
        if '.instRepr' in n:return 'old Repr matcher',''
        if '.instDecidableEq' in n:return 'derived equality',''
        if re.search(r'\.match_\d+$',n):return 'generated matcher',''
        if any(kind=='inductive' and n.startswith(ind+'.') for ind,(_,kind,_) in explicit.items()):
            return 'inductive auxiliary',''
        raise ValueError('Unclassified '+n)
    table=['name\tarchived_module\tcomplete\tderivation\tdirect_in_type\tarchived_axiom\tcorrespondence\tdraft_line']
    counts=Counter()
    for n in sorted(names):
        m,axiom,_=graph[n]
        require(axiom=='false','archived type reached '+n)
        label,line=classify(n,m)
        direct=any(n in ds for ds in roots.values())
        if direct:require(label in ('Init','explicit name','constructor name'),n)
        counts[label]+=1
        table.append('\t'.join(map(str,(n,m,int(n in a),int(n in b),int(direct),axiom,label,line))))
    print('Archived types reach',len(names),'names in total, including',len(set.union(*roots.values())),
          'direct references. Both old proofs use three standard axioms.')
    print(dict(counts))
    return '\n'.join(table)+'\n'

def check(write=False):
    src,origins=prepare()
    bridge=(HERE/'Contact.lean').read_text()
    inv=inventory({'SearchCore':src,'Contact':bridge})
    for name,text in [('SearchCore.lean',src),('origins.tsv',origins),('inventory.tsv',inv)]:
        require((HERE/name).read_text()==text,'out of date '+name)
    for text in [src,bridge]:
        require(not re.search(r'\b(axiom|sorry|admit|unsafe|partial|extern|native_decide|propext|funext|classical|noncomputable|implemented_by|sorryAx|Quot|Classical)\b',text),'forbidden token')
    require(re.findall(r'^import .*$',bridge,re.M)==['import SearchCore','import ProbeModels'],'contact imports')
    spec=(HERE.parent/'ProbeModels.lean').read_text()
    require('(ro_less Q e o d x ↔ pg_seen τ j)' in spec and
            'fun _ _ h => (pg_location w r ee dc h).2.2.1' in spec,'missing stage law')
    report=(HERE/'init-check.txt').read_text().splitlines()
    require(report[0]=='SearchCore.lean SHA256 '+sha(src.encode()),'stale Init check')
    require(report[1:]==["'"+n+"' does not depend on any axioms" for n in declarations(src)],
            'wrong Init axiom report')
    # In the second Init-only check the first 185 lines were identical.
    # Reassemble the exact input and verify all 206 results in command order.
    extra=[(HERE/(m+'.lean')).read_text() for m in ('Positive','SearchExtremes')]
    assembled=src+''.join(re.sub(r'^import [^\n]+\n','',m,flags=re.M) for m in extra)
    require(re.findall(r'^import .*$',assembled,re.M)==['import Init'],'arithmetic imports')
    more=(HERE/'positive-check.txt').read_text().splitlines()
    require(more[0]=='SearchCore + Positive + SearchExtremes SHA256 '+sha(assembled.encode()),
            'stale positive check')
    labels=[]
    for part in extra:
        labels.extend('Concise.ConstructiveScope.'+name
                      for name in re.findall(r'^#print axioms ([\w.]+)$',part,re.M))
    require(len(labels)==21 and set(labels)==set(declarations(''.join(extra))) and
            more[1:]==["'"+n+"' does not depend on any axioms" for n in labels],
            'wrong positive axiom report')
    original=LEGACY.read_text().splitlines()
    for lo,hi in ((993,1027),(1072,1074),(1147,1150)):
        require('\n'.join(original[lo-1:hi]) in extra[0],'guarded source at '+str(lo))
    print(len(report)+len(more)-2,'empty Init axiom reports and',len(declarations(bridge)),
          'comparison declarations. Original module graph pending.')
    table=history(src)
    path=HERE/'history.tsv'
    if write:path.write_text(table)
    require(path.read_text()==table,'out of date history.tsv')
    run()

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--write-history',action='store_true')
    check(ap.parse_args().write_history)
