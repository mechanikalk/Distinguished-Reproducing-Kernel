"""Check recorded evidence without running Lean. Requires the pinned parent archive."""
import sys
from pathlib import Path
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parent))
from replay_rules import HERE,PIN,PROMISES,Counter,baseline,json,make_source,require,sha,sources,NS,OLD,FILES,TAG
import re

PINS = {
    "Distinction.lean": "c8e3c2cf04d13fe22808fc387defbadd4b3a7c4336fddfcb2c246ec760008bd1",
    "Reflection.lean": "7cebbe485bb6617875c5fdb3ed564bffe690692c7dcbd6ede2bffc4ac16ecd40",
    "Literals.lean": "383663b3c3b21457e51a198f377a912a1f3fba43a7402be1b4a8584d1e540a36",
    "Telescope.lean": "0467704074f82bbd7c315dee4d5b7378f4775e0d8079a259762ee3040b5b4559",
    "replay_rules.py": "b700b00bec796d9248dbe52877e1726926d2479c75e9883d504e727044065b2a",
    "rules-input.txt": "f9de1cd2235f6a846f846fc519332500959986401259cdc2f3463618733c929a",
    "rules-audit.json": "5ae31e467d3dcb91b176a73097e262d9ab1cf8d023f5f3a12df88357c673d033",
    "rules-replay.log": "32d629628de3f2de3964e5cfd5980e3c4c4626d1f497d140a8345c3d1f7eabe9"
}

def retained():
    f=(HERE/'Telescope.lean').read_text()
    body=f.split('def transport : Prop :=')[1].split('theorem reduction')[0]
    keep=sorted({int(i) for i in re.findall('raw([0-9]{2})',body)})
    require(keep==[1,15,18,21,22,23,24,27], 'retained list')
    return keep

def render_index(p,src):
    def link(name):
        r=src['names'][NS+name]
        return f"[{name}]({r['file']}#L{r['line']})"
    reductions={13:'polarity_exact',19:'demorgan',25:'list_exact',31:'copy_exact',36:'reduction'}
    keep=retained()
    require(sorted([*keep,*reductions])==[1,13,15,18,19,21,22,23,24,25,27,31,36], 'coverage')
    out=['# Rule inventory','','The two directions in '+link('reduction')+
         ' cover the 162 original equality signatures including the listed universe instances. '
         'The historical side includes six auxiliary instantiations. '
         'The right side retains eight schemes, three concrete literal equalities, four families of simpler '
         'tests and two table principles. The README spells out the dependencies. All 162 original '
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
    a=json.loads((HERE/'rules-audit.json').read_bytes())
    log=(HERE/'rules-replay.log').read_text().splitlines()
    src=sources(p)
    require(a['prior']==PIN and
            a['sources']=={f:PINS[f] for f in FILES+['replay_rules.py']},'source checksums')
    text=make_source(p)
    require((HERE/'rules-input.txt').read_bytes()==text.encode() and sha(text.encode())==a['input_sha256'],
            'combined input')
    require(a['selection']==src and a['newly_proved']==[] and
            a['reproduced']=={n:p['rows'][n]['statement'].strip() for n in p['targets']},'historical comparison')
    for field in ('types','entries','axes','paths','rows','generated'):
        before={json.dumps(r,sort_keys=True) for r in p['eq'][field]}
        after={json.dumps(r,sort_keys=True) for r in a[field]}
        require(before<=after and len(after)==len(a[field]),'prior entries '+field)
    delta={tuple(r) for r in a['entries']}-{tuple(r) for r in p['eq']['entries']}
    expected={(n,'Screen',r['kind']) for n,r in src['names'].items()}
    require(delta==expected|{(NS+'existence.match_1_1','Screen','definition')} and
            len(a['generated'])==len(p['eq']['generated']) and
            a['proofs']==p['eq']['proofs']+34,'new declarations')
    prev=p['previous']
    require(a['proved_iff']==prev['proved_iff'] and a['iffChecks']==prev['iffChecks'] and
            a['exactChecks']==[[n,src['targets'][n]] for n in p['targets']] and
            len(p['targets'])==162 and len(set(src['targets'].values()))==36 and
            len(src['names'])==46,'exact statements and logical counterparts')
    require((HERE/'rules-index.md').read_text()==render_index(p,src),'inventory')
    terms={n:(m,k) for n,m,k in a['entries']}
    types=dict(a['types'])
    paths={row['root']:row['deps'] for row in a['paths']}
    roots={r['name']:r for r in a['rows']}
    previous=prev['selection']
    repairs=previous['earlier']
    names=set(src['names'])|set(dict(p['eq']['axes']))
    require(terms.keys()==types.keys() and len(terms)==len(a['entries'])==a['declarations']==len(a['types'])
            and all(v.strip() for v in types.values()),'declaration inventory')
    require(names==paths.keys()==roots.keys() and len(names)==len(a['paths'])==len(a['rows'])==370+len(src['names']),
            'root inventory')
    require(len(previous['iff'])==153 and len(repairs)==2 and
            set(terms).isdisjoint(p['old']),'historical exclusions')
    require(dict(a['axes'])=={n:[] for n in names} and len(a['axes'])==370+len(src['names']),'axioms in repaired kernel')
    for n,r in roots.items():
        m,k=terms[n]
        d=paths[n]
        if n in src['names']:
            kind=src['names'][n]['kind']
            require(m=='Screen','new source ownership')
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
            set(a['owners'])<=set(a['source_imports'])|{'Recording','Repair','Logic','Strength','Tags','Screen','LegacyGenerated'} and
            a['excluded']==p['excluded'] and not set(a['owners'])&set(a['excluded']),'module list')
    closure=set().union(*(set(d) for d in paths.values()))
    require(len(closure)==len(a['legacy']) and closure==set(a['legacy']) and
            set(a['legacyOwners'])=={terms[n][0] for n in closure} and
            set(a['legacyOwners'])-set(p['eq']['owners'])=={'Screen'} and
            a['source_imports']==p['eq']['source_imports'],'direct closure')
    require(not set(terms)&{'propext','Classical.choice','Quot.sound','sorryAx'} and
            not any('LegacyCapture' in n for n in terms),'unexpected alias or axiom')
    require(not closure & {'funext','propext','Quot.sound','Classical.choice'},'extensionality')
    kinds=Counter(k for m,k in terms.values())
    require(kinds.keys()<={'definition','theorem','inductive','constructor','recursor'} and
            kinds['theorem']==a['proofs'] and a['theorems']==292+sum(v['kind']=='theorem' for v in src['names'].values()),'term kinds')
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
    require({OLD+f'raw{i:02d}' for i in range(1,37)}<=set(paths[NS+'reduction']) and
            {'demorgan','copy_exact','polarity_exact','list_exact','nine_table','existence',
             'retained','localRules','transport'}<=used('reduction'),'historical reduction')
    require({'maps_exact','distinguish_iff','negative_exact'}<=used('nine_table') and
            OLD+'nine_alternate' in paths[NS+'nine_table'],'nine biconditionals')
    require({'same_bit','double_bit','observed_depth'}<=used('same_bit') and
            {'separates_iff','maps_relative'}<=used('complete_iff') and
            TAG+'reflection_exact' in paths[NS+'complete_iff'] and
            TAG+'residual' in paths[NS+'residual_exact'],'reflection')
    require({'forced','normalized'}<=used('existence') and
            {'double_or','double_and','double_arrow'}<=used('laws'),'assignment semantics')
    print(f"Verified the joint reduction for 162 targets. Eight original schemes remain alongside the explicit tests. "
          f"Checked records for {a['proofs']} proofs and {a['checked']} declarations.")
    return a

if __name__=='__main__':
    check()
