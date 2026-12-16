"""Combine old labels, old proof-axiom lists, and rechecked type dependencies.
An identical name or statement alone is never labelled as recovery.
"""
from pathlib import Path
import json, gzip, csv, sys, collections
from replay import ROOT,require

def data():
    old=json.load(gzip.open(ROOT/'prior/historical-types.json.gz'))['entries']
    tags=json.loads((ROOT/'prior/coherence-history.json').read_text())['classes']
    require(len(old)==7343 and set(tags)==set(old),'Historical inventory changed')
    def read(file):
        with (ROOT/'history'/file).open() as f:
            return {row['name']:row for row in csv.DictReader(f,delimiter='\t')}
    statuses=read('type-audit.tsv')
    flags=read('axioms-by-type.tsv')
    current=set(json.load(gzip.open(ROOT/'audit.json.gz'))['members'])
    require(set(statuses)==set(flags)=={k for k,v in tags.items() if v.startswith('open_')},
            'Historical comparison coverage changed')
    rows=['name\tprior_class\topen_comparison\tname_in_current_theorems\thistorical_proof_axioms\ttype_finding\tchecked_type_axioms\thistorical_statement']
    for name,entry in sorted(old.items()):
        status=statuses.get(name)
        ax=','.join(k for k,v in flags.get(name,{}).items() if k!='name' and v=='1')
        rows.append('\t'.join([name,tags[name],str(status is not None),str(name in current),
            ','.join(entry['axioms']) or 'none',status['finding'] if status else 'outside type recheck',
            (ax or 'none') if status else 'outside type recheck',' '.join(entry['statement'].split())]))
    return '\n'.join(rows)+'\n'

if __name__=='__main__':
    table=data()
    path=ROOT/'historical.tsv'
    if '--save' in sys.argv: path.write_text(table)
    require(path.read_text()==table,'Historical comparison inventory changed')
    print('All 7343 historical statements indexed. The 2435 open comparisons retain their prior status.')
