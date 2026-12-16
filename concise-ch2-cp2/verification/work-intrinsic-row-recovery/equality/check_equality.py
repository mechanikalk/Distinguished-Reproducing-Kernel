"""Check recorded evidence without running Lean. Requires the pinned parent archive."""
import sys
from pathlib import Path
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parent))
from replay_equality import HERE,PIN,PROMISES,Counter,baseline,json,make_source,require,sha,sources,NS,OLD,FILES,TAG,SCREEN,CORE
import re

PINS = {
    "Self.lean": "9032b3f0c2a68e16e1dbe0336651d91147e852175e43ad14a4999ae64a2f1db0",
    "Descent.lean": "3cececf949df4457e10456638c1fd48ef52def1565837269897629d2a0a11a3a",
    "Truth.lean": "488ef7c41dada160a84f03cd965a0bc295f27eaef7f8306ca56f6d45d8bd0948",
    "PointTest.lean": "62dde1228fc752bdf78cfc1360a5e349f447750db402412bae85498706d7867e",
    "Cost.lean": "0bb4ac343224cdcf184046c495cac7b6b2153e38b795d001d0678878158121a9",
    "replay_equality.py": "62a67f0e83d936989359dffdc4efc0e72777af768efc184c8f7017bc34af1063",
    "equality-input.txt": "d81bcdb43d9cbb8b07e667c6a7d54c2a8393e778990705350f9e984fa5785dc6",
    "equality-audit.json": "73e40eaccecb293ad16a2e63ccea29052ac6e3cc6d81162e249c4ae0f58a351c",
    "equality-replay.log": "f7905dd625ef9c02930daf46fede24ea4a26b4afcba0e2ca174f7146a4a4eb44"
}

def retained():
    f=(HERE/'Cost.lean').read_text()
    body=f.split('def remaining : Prop :=')[1].split('theorem cost')[0]
    keep=sorted({int(i) for i in re.findall('raw([0-9]{2})',body)})
    full=f.split('def independent : Prop :=')[1].split('theorem unrestricted_cost')[0]
    arbitrary=sorted({int(i) for i in re.findall('raw([0-9]{2})',full)})
    require(keep==[15] and arbitrary==[15,23], 'retained list')
    return keep

def render_index(p,src):
    def link(name):
        r=src['names'][NS+name]
        return f"[{name}]({r['file']}#L{r['line']})"
    reductions={1:'singleton',23:'combined'}
    keep=retained()
    require(sorted([*keep,*reductions])==[1,15,23], 'coverage')
    out=['# Rule inventory','','For independent universe levels '+link('unrestricted_cost')+
         ' keeps raw15 and the general raw23. The table below shows the common-universe reduction. '
         'The two directions in '+link('cost')+
         ' cover the 162 historical names with functions specialized to the common universe Type u. '
         'The historical side includes six auxiliary instantiations. '
         'The right side retains one original scheme plus explicit conditions. See '+link('further')+' for mixed universes. The README spells out the dependencies. All 162 original '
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
    a=json.loads((HERE/'equality-audit.json').read_bytes())
    log=(HERE/'equality-replay.log').read_text().splitlines()
    src=sources(p)
    require(a['prior']==PIN and
            a['sources']=={f:PINS[f] for f in FILES+['replay_equality.py']},'source checksums')
    text=make_source(p)
    require((HERE/'equality-input.txt').read_bytes()==text.encode() and sha(text.encode())==a['input_sha256'],
            'combined input')
    require(a['selection']==src and a['newly_proved']==[] and
            a['reproduced']=={n:p['rows'][n]['statement'].strip() for n in p['targets']},'historical comparison')
    for field in ('types','entries','axes','paths','rows','generated'):
        before={json.dumps(r,sort_keys=True) for r in p['base'][field]}
        after={json.dumps(r,sort_keys=True) for r in a[field]}
        require(before<=after and len(after)==len(a[field]),'prior entries '+field)
    delta={tuple(r) for r in a['entries']}-{tuple(r) for r in p['base']['entries']}
    expected={(n,'EqualityTest',r['kind']) for n,r in src['names'].items()}
    require(delta==expected|{('Sigma.fst','Init.Core','definition'),('Sigma.snd','Init.Core','definition')} and
            len(a['generated'])==len(p['base']['generated']) and
            a['proofs']==p['base']['proofs']+40,'new declarations')
    prev=p['previous']
    require(a['proved_iff']==prev['proved_iff'] and a['iffChecks']==prev['iffChecks'] and
            a['exactChecks']==[[n,src['targets'][n]] for n in p['targets']] and
            len(p['targets'])==162 and len(set(src['targets'].values()))==36 and
            len(src['names'])==53,'exact statements and logical counterparts')
    require((HERE/'equality-index.md').read_text()==render_index(p,src),'inventory')
    terms={n:(m,k) for n,m,k in a['entries']}
    types=dict(a['types'])
    paths={row['root']:row['deps'] for row in a['paths']}
    roots={r['name']:r for r in a['rows']}
    previous=prev['selection']
    repairs=previous['earlier']
    names=set(src['names'])|set(dict(p['base']['axes']))
    require(terms.keys()==types.keys() and len(terms)==len(a['entries'])==a['declarations']==len(a['types'])
            and all(v.strip() for v in types.values()),'declaration inventory')
    require(names==paths.keys()==roots.keys() and len(names)==len(a['paths'])==len(a['rows'])==468+len(src['names']),
            'root inventory')
    require(len(previous['iff'])==153 and len(repairs)==2 and
            set(terms).isdisjoint(p['old']),'historical exclusions')
    require(dict(a['axes'])=={n:[] for n in names} and len(a['axes'])==468+len(src['names']),'axioms in repaired kernel')
    for n,r in roots.items():
        m,k=terms[n]
        d=paths[n]
        if n in src['names']:
            kind=src['names'][n]['kind']
            require(m=='EqualityTest','new source ownership')
        elif n.startswith(CORE):
            kind=p['base']['selection']['names'][n]['kind']
            require(m=='Extraction','prior logic ownership')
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
            set(a['owners'])<=set(a['source_imports'])|{'Recording','Repair','Logic','Strength','Tags','Screen','Extraction','EqualityTest','LegacyGenerated'} and
            a['excluded']==p['excluded'] and not set(a['owners'])&set(a['excluded']),'module list')
    closure=set().union(*(set(d) for d in paths.values()))
    require(len(closure)==len(a['legacy']) and closure==set(a['legacy']) and
            set(a['legacyOwners'])=={terms[n][0] for n in closure} and
            set(a['legacyOwners'])-set(p['base']['owners'])=={'EqualityTest'} and
            a['source_imports']==p['base']['source_imports'],'direct closure')
    require(not set(terms)&{'propext','Classical.choice','Quot.sound','sorryAx'} and
            not any('LegacyCapture' in n for n in terms),'unexpected alias or axiom')
    require(not closure & {'funext','propext','Quot.sound','Classical.choice'},'extensionality')
    kinds=Counter(k for m,k in terms.values())
    require(kinds.keys()<={'definition','theorem','inductive','constructor','recursor'} and
            kinds['theorem']==a['proofs'] and a['theorems']==366+sum(v['kind']=='theorem' for v in src['names'].values()),'term kinds')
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
    require({OLD+f'raw{i:02d}' for i in range(1,37)}<=set(paths[NS+'cost']) and
            {'remaining','combined','singleton','map_exact','fixed_exact','mixed','levels',
             'failed','sameMap'}<=used('cost') and CORE+'joint' in paths[NS+'cost'] and
            SCREEN+'reduction' in paths[NS+'core_table'] and 'cost' in used('core_table') and
            'Concise.FieldModel.constructed_whole' not in paths[NS+'cost'],'historical reduction')
    require({OLD+f'raw{i:02d}' for i in range(1,37)}<=set(paths[NS+'unrestricted_cost']) and
            {'singleton','map_exact','independent'}<=used('unrestricted_cost') and
            CORE+'joint' in paths[NS+'unrestricted_cost'],'unrestricted signatures')
    require({'fixed_exact','unique_sections','subtype_values'}<=used('fixed_exact') and
            {'sorts','historical_fixed'}<=used('historical_sorts') and
            {'lowerTypes','historical_fixed'}<=used('historical_types') and
            {'cost','map_exact','lowerTypes'}<=used('further') and
            {'unchanged_exact'}<=used('observation'),'additional universes')
    require({'positive_iff','negative_iff','cases_exact','reflects_here','equivalent'}<=used('exact_profile')
            and {'profile_no','profile_yes'}<=used('positive_iff')
            and {'profile_no','profile_yes'}<=used('negative_iff') and
            {'exact_profile','fixed_exact'}<=used('boundary') and
            CORE+'historical_em' in paths[NS+'boundary'] and
            {'normalized_unique','reflects_here','cases_exact'}<=used('fixed_inputs')
            and {'binary','finite_all'}<=used('vectors'),'equality tests')
    print(f"Verified 162 signatures with two unchanged schemes for arbitrary universes and one at a common level, plus explicit tests. "
          f"Checked records for {a['proofs']} proofs and {a['checked']} declarations.")
    return a

if __name__=='__main__':
    check()
