"""Cross-check the historical signatures. Name overlap alone earns no credit."""
import gzip,json
from collections import Counter
from replay_reading import ROOT,require,sha

PIN='bf53ab76238a5f7a20893a8fb3cadc00fa10f5e92570d59362a58ff0c4478a99'
LEDGER=ROOT/'prior/historical-types.json.gz'

def rebuild(save=False):
    raw=(ROOT.parent/'work-intrinsic-joint-adjoints/joint-basis.json').read_bytes()
    require(sha(raw)==PIN,'Historical basis changed')
    b=json.loads(raw)
    selected={k:v for k,v in b['entries'].items() if v['report'] is not None}
    data=json.dumps({'basis':PIN,'reports':b['reports'],'entries':selected},
        sort_keys=True,ensure_ascii=False,separators=(',',':')).encode()
    if save:
        LEDGER.write_bytes(gzip.compress(data,mtime=0))
    require(data==gzip.decompress(LEDGER.read_bytes()),'Signature inventory drift')
    return sha(data)

def catalog(entries,d):
    raw=gzip.decompress(LEDGER.read_bytes())
    require(sha(raw)=='7eb05d8b577eefd63d71101582d4cc48757c605dfe28f33d22d2fa306359cf6d','Historical signature hash')
    hist=json.loads(raw)
    old=hist['entries']
    classes=json.loads((ROOT/'prior/coherence-history.json').read_bytes())['classes']
    require(classes.keys()==old.keys() and len(old)==7343 and hist['basis']==PIN,'Ledger scope')
    require(len(hist['reports'])==42 and all(x['statement'] and 0<=x['report']<42 for x in old.values()),
        'Historical source inventories')
    pending={n for n,c in classes.items() if c.startswith('open_')}
    clean={n for n,row in old.items() if not row['axioms']}
    require(len(clean)==4625 and clean.isdisjoint(pending),'Original empty axiom claims')
    replacements=old.keys()-clean-pending
    require(len(replacements)==283 and len(pending)==2435,'Repaired and open')
    current=set(d['paired_membership'])
    require(not (current & (pending|replacements)), 'A historical proof previously replaced or open was reused')
    costs=Counter(tuple(old[n]['axioms']) for n in pending)
    require(all('propext' in row for row in costs),'Historical open set changed')
    out=['# Historical statement audit','',
        'The [signature file](prior/historical-types.json.gz) supplies the reported type, earlier axiom list and source report for every name in the [historical ledger](prior/coherence-history.json). The [paired inventory](paired-inventory.md) separately supplies every current theorem and its role. Lean uses neither ledger as a proof input.','',
        '## The 7,343 earlier names','',
        '| Historical class | Names | In recovery | In abstract proofs | In full replay |',
        '|---|---:|---:|---:|---:|']
    for title,names in [('Reported with empty axiom lists',clean),
        ('Credited earlier repairs or replacements',replacements),('Open',pending),('Total',set(old))]:
        col=[len(names)]+[len(current & names & set(d[k])) for k in ('contactRecovery','direct','paired_membership')]
        out.append('| '+title+' | '+' | '.join(f'{n:,}' for n in col)+' |')
    out+=['','The last three columns are nested name intersections. They confer no new credit. The 4,908 retained entries include 283 historical repairs or replacements whose earlier proofs used axioms. The count cannot be read as 4,908 exact axiom-free replays.','',
        '## Dependencies reported on the 2,435 outstanding names','',
        '| Previous axiom list | Names |','|---|---:|']
    for cost,count in costs.most_common():
        out.append('| '+', '.join(cost)+f' | {count:,} |')
    out+=['','These are dependencies of the earlier proofs. They do not establish that the propositions require any of those axioms.','',
       '## Original statement types still open','',
       'Names are grouped by their current ledger class. The index retains implicit arguments, type dependencies and conditional hypotheses as supplied by the earlier report.','']
    for kind in sorted({classes[n] for n in pending}):
        names=sorted(n for n in pending if classes[n]==kind)
        out+=[f'### {kind} ({len(names):,})','']
        for n in names:
            out += ['#### `'+n+'`','','~~~lean',old[n]['statement'],'~~~','']
    return '\n'.join(out)
