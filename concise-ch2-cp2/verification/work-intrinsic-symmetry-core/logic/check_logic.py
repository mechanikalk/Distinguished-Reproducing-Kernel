"""Check recorded evidence without running Lean. Requires the pinned parent archive."""
import sys
from pathlib import Path
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parent))
from replay_logic import HERE,PIN,PROMISES,Counter,baseline,json,make_source,require,sha,sources,NS,OLD,FILES,TAG,SCREEN
import re

PINS = {
    "Collapse.lean": "bec4e025a70e76d779e173186a957f2feba83a7fcd2a6c9d8786708cc1138f76",
    "Erase.lean": "62cdad6cf613509eb1c2aa43902964969898244097d5e729d2aa006a6c8fb936",
    "Counting.lean": "9444629ec9b8bdb7346b3256699cd4349f876604f17727f9e871db5d8ea5f3ac",
    "Lift.lean": "b128106e0deeca21ae77a8f22b962bb3986951c291b3b9905ac57f42c317034b",
    "JointLogic.lean": "b1b6325bcbbe386b4a9a5fafcc239599cf1b92996d416ff2d8b96f13822e44fc",
    "replay_logic.py": "392b0504991d7e16518133c57417d2bdcb5d0dc7fad464400c4edee8a0a5ee7e",
    "logic-input.txt": "87484b168ce9952e7a27efd5e2d5dee8c9f391490bd411a7f9a542cc0dd16a09",
    "logic-audit.json": "dd47da23c4fccbf14012d1ae43104497e2f4137bdf07d73a869f9bb52ede6b34",
    "logic-replay.log": "acaf5b555f9a1796bfed8bee5e6f3404416db5eb0434634a805cb2b9bca78643"
}

def retained():
    f=(HERE/'JointLogic.lean').read_text()
    body=f.split('def core : Prop :=')[1].split('theorem joint')[0]
    keep=sorted({int(i) for i in re.findall('raw([0-9]{2})',body)})
    require(keep==[1,15,23], 'retained list')
    return keep

def render_index(p,src):
    def link(name):
        r=src['names'][NS+name]
        return f"[{name}]({r['file']}#L{r['line']})"
    reductions={18:'count_exact',21:'count_exact',22:'count_exact',24:'finite',27:'extraction'}
    keep=retained()
    require(sorted([*keep,*reductions])==[1,15,18,21,22,23,24,27], 'coverage')
    out=['# Rule inventory','','The two directions in '+link('joint')+
         ' cover the 162 original equality signatures including the listed universe instances. '
         'The historical side includes six auxiliary instantiations. '
         'The right side retains three original schemes alongside the explicit tests and their instances. The README spells out the dependencies. All 162 original '
         'equalities remain open. The count in each row includes every original name with that signature.',
         '','| Signature | Step | Count | Representative |','|---|---|---:|---|']
    for i,g in enumerate(p['forms'],1):
        how='Retained' if i in keep else link(reductions[i]) if i in reductions else 'Earlier reduction'
        out.append(f'| raw{i:02d} | {how} | {len(g)} | `{g[0]}` |')
    out+=['','## All historical names','','| Original name | Signature | Biconditional |','|---|---|---|']
    for n in p['targets']:
        logical='Proved' if n in p['previous']['proved_iff'] else 'Pending'
        out.append(f"| `{n}` | {src['targets'][n].split('.')[-1]} | {logical} |")
    out+=['','## New statements','','| Proof or definition | Kind |','|---|---|']
    for n,r in src['names'].items():
        out.append(f"| {link(n[len(NS):])} | {r['kind']} |")
    return '\n'.join(out)+'\n'

def check():
    p=baseline()
    for name,digest in PINS.items():
        require(sha((HERE/name).read_bytes())==digest,'changed file '+name)
    a=json.loads((HERE/'logic-audit.json').read_bytes())
    log=(HERE/'logic-replay.log').read_text().splitlines()
    src=sources(p)
    require(a['prior']==PIN and
            a['sources']=={f:PINS[f] for f in FILES+['replay_logic.py']},'source checksums')
    text=make_source(p)
    require((HERE/'logic-input.txt').read_bytes()==text.encode() and sha(text.encode())==a['input_sha256'],
            'combined input')
    require(a['selection']==src and a['newly_proved']==[] and
            a['reproduced']=={n:p['rows'][n]['statement'].strip() for n in p['targets']},'historical comparison')
    for field in ('types','entries','axes','paths','rows','generated'):
        before={json.dumps(r,sort_keys=True) for r in p['screen'][field]}
        after={json.dumps(r,sort_keys=True) for r in a[field]}
        require(before<=after and len(after)==len(a[field]),'prior entries '+field)
    delta={tuple(r) for r in a['entries']}-{tuple(r) for r in p['screen']['entries']}
    expected={(n,'Extraction',r['kind']) for n,r in src['names'].items()}
    require(delta==expected and
            len(a['generated'])==len(p['screen']['generated']) and
            a['proofs']==p['screen']['proofs']+40,'new declarations')
    prev=p['previous']
    require(a['proved_iff']==prev['proved_iff'] and a['iffChecks']==prev['iffChecks'] and
            a['exactChecks']==[[n,src['targets'][n]] for n in p['targets']] and
            len(p['targets'])==162 and len(set(src['targets'].values()))==36 and
            len(src['names'])==52,'exact statements and logical counterparts')
    require((HERE/'logic-index.md').read_text()==render_index(p,src),'inventory')
    terms={n:(m,k) for n,m,k in a['entries']}
    types=dict(a['types'])
    paths={row['root']:row['deps'] for row in a['paths']}
    roots={r['name']:r for r in a['rows']}
    previous=prev['selection']
    repairs=previous['earlier']
    names=set(src['names'])|set(dict(p['screen']['axes']))
    require(terms.keys()==types.keys() and len(terms)==len(a['entries'])==a['declarations']==len(a['types'])
            and all(v.strip() for v in types.values()),'declaration inventory')
    require(names==paths.keys()==roots.keys() and len(names)==len(a['paths'])==len(a['rows'])==416+len(src['names']),
            'root inventory')
    require(len(previous['iff'])==153 and len(repairs)==2 and
            set(terms).isdisjoint(p['old']),'historical exclusions')
    require(dict(a['axes'])=={n:[] for n in names} and len(a['axes'])==416+len(src['names']),'axioms in repaired kernel')
    for n,r in roots.items():
        m,k=terms[n]
        d=paths[n]
        if n in src['names']:
            kind=src['names'][n]['kind']
            require(m=='Extraction','new source ownership')
        elif n.startswith(SCREEN):
            kind=p['screen']['selection']['names'][n]['kind']
            require(m=='Screen','prior rules ownership')
        elif n.startswith(TAG):
            kind=p['eq']['selection']['names'][n]['kind']
            require(m=='Tags','prior equality ownership')
        elif n.startswith(OLD):
            kind=p['logic']['selection']['names'][n]['kind']
            require(m=='Strength','prior source ownership')
        elif n in repairs:kind='theorem'
        else:kind=previous['names'][n]['kind']
        require(k==kind==r['kind'] and r['module']==m and r['type']==types[n] and
                r['is_theorem']==(kind=='theorem') and n in d and len(set(d))==len(d) and set(d)<=terms.keys(),n)
        if n in repairs:
            new=repairs[n]
            require(new in d and types[n]==types[new],n+' proof')
        if n in previous['iff'].values():require((m,k)==('Logic','theorem'),n)
        if n in previous['blocked'].values():require((m,k)==('Logic','definition'),n)
    require(len(terms)+len(a['generated'])==a['checked'] and
            len(set(a['generated']))==len(a['generated']) and
            set(a['generated']).isdisjoint(terms),'recursor inventory')
    require(set(a['owners'])=={m for m,k in terms.values()} and
            set(a['owners'])<=set(a['source_imports'])|{'Recording','Repair','Logic','Strength','Tags','Screen','Extraction','LegacyGenerated'} and
            a['excluded']==p['excluded'] and not set(a['owners'])&set(a['excluded']),'module list')
    closure=set().union(*(set(d) for d in paths.values()))
    require(len(closure)==len(a['legacy']) and closure==set(a['legacy']) and
            set(a['legacyOwners'])=={terms[n][0] for n in closure} and
            set(a['legacyOwners'])-set(p['screen']['owners'])=={'Extraction'} and
            a['source_imports']==p['screen']['source_imports'],'direct closure')
    require(not set(terms)&{'propext','Classical.choice','Quot.sound','sorryAx'} and
            not any('LegacyCapture' in n for n in terms),'unexpected alias or axiom')
    require(not closure & {'funext','propext','Quot.sound','Classical.choice'},'extensionality')
    kinds=Counter(k for m,k in terms.values())
    require(kinds.keys()<={'definition','theorem','inductive','constructor','recursor'} and
            kinds['theorem']==a['proofs'] and a['theorems']==326+sum(v['kind']=='theorem' for v in src['names'].values()),'term kinds')
    ext={n:(m,k,types[n]) for n,(m,k) in terms.items() if m.startswith(('Drk.','Mathlib.','Batteries.'))}
    require(len(ext)==len(a['external']) and set(ext)<=closure and
            ext=={n:(m,k,t) for n,m,k,t in a['external']},'external terms')
    require(a['trust']==a['imports']==0 and a['control_rejected'] and 'Corrupted proof rejected' in log and
            f"Checked {a['checked']} declarations at trust level zero." in log and
            'Checked 2 exact proof replacements, 0 unchanged historical proofs and 0 statement-only declarations' in log and
            f"All {len(names)} roots have empty axiom lists after replay" in log and
            f"Replayed {a['declarations']} submitted declarations with {a['proofs']} proofs and "
            f"{len(a['generated'])} additional recursors" in log,'kernel evidence')
    require(len(a['memberships'])==3 and all(any(l.startswith(f"Verified {a['proofs']} {tag} memberships each")
            and l in log and 'universally under WholeComparison' in l for l in a['memberships'])
            for tag in PROMISES),'membership evidence')
    require('Compared 162 original equality statements including all binders' in log and
            'Restored one factored Fin numeral proof for structural comparison' in log,'interface comparison')
    def used(thm):
        return {n[len(NS):] for n in paths[NS+thm] if n.startswith(NS)}
    require({OLD+f'raw{i:02d}' for i in range(1,37)}<=set(paths[NS+'joint']) and
            {'count_exact','finite','deletion','extraction','core','blank_rule',
             'liftStable','nine_iff'}<=used('joint') and
            {SCREEN+'copy_exact',SCREEN+'list_exact',SCREEN+'polarity_exact'}<=set(paths[NS+'joint']) and
            SCREEN+'reduction' in paths[NS+'relative'] and 'joint' in used('relative') and
            'Concise.FieldModel.constructed_whole' not in paths[NS+'joint'],
            'historical reduction')
    require({'liftTest','excluded','eliminate','lift_of_constant'}<=used('historical_em') and
            'Concise.FieldModel.constructed_whole' not in paths[NS+'historical_em'] and
            SCREEN+'transport' not in paths[NS+'historical_em'] and TAG+'extra' not in paths[NS+'historical_em'],
            'excluded middle')
    require({'division_iff','from_stable','eliminate'}<=used('division_iff') and
            OLD+'division_stable' in paths[NS+'division_iff'] and
            {'nine_iff','excluded'}<=used('nine_bits') and
            {'historical_em'}<=used('actual') and SCREEN+'normalized' in paths[NS+'actual'],
            'bit coverage')
    require({'profile','profile_exact','historical_em'}<=used('profile_reflection') and
            'historical_em' in used('profile_cost'),'reflection test')
    print(f"Verified the reduction for 162 targets. Three original schemes remain alongside the explicit tests. "
          f"Checked records for {a['proofs']} proofs and {a['checked']} declarations.")
    return a

if __name__=='__main__':
    check()
