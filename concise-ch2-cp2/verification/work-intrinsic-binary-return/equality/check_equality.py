"""Check recorded evidence without running Lean. Requires the pinned parent archive."""
import sys
from pathlib import Path
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parent))
from replay_equality import HERE,PIN,PROMISES,Counter,baseline,json,make_source,require,sha,sources,NS,OLD,FILES
import re

PINS = {
    "Negation.lean": "82e112fff689fc6ff77fb8de5261c09d879087ef417064042dea1134960a91dd",
    "Finite.lean": "b723ce384d955ff6954539cee10c6eb6fe21b1a511c48fa47f2802aa2cfd15d7",
    "Tags.lean": "fe528a5b7f59a6000c15d9473db8f188804429b1de4401f0ba538b59843f3960",
    "replay_equality.py": "78117167b686e5fd7948d8fa2791e80a9721fd40ba75037c89ca0b74b6988bf6",
    "equality-input.txt": "934049053e5c2c71344006ca7a0aecd64d2b2467b3c2ceabc18d4092854bbafb",
    "equality-audit.json": "bd359248ac867c6143989f73c412ab4500268d896a2af4791b733c560809e6ee",
    "equality-replay.log": "670087ae5c4cd4ae3f1761e82f64b34a944bb4f63596b62dcfd93cb713894ec2"
}


def retained():
    f=(HERE/'Finite.lean').read_text()
    body=f.split('def basis : Prop :=')[1].split('theorem compress')[0]
    keep=[int(i) for i in re.findall('raw([0-9]{2})',body)]
    require(keep==[1,13,15,18,19,21,22,23,24,25,27,31,36], 'retained list')
    return keep

def render_index(p,src):
    def link(name):
        r=src['names'][NS+name]
        return f"[{name}]({r['file']}#L{r['line']})"
    old={2,3,4,5,6,7,8,9,14,20,26,29,30,35}
    reductions={10:'certificate_exact',11:'certificate_exact',12:'certificate_exact',
        16:'list_nil',17:'remove_rule',28:'associative',32:'projective_exact',33:'projective_exact',34:'projective_exact'}
    keep=retained()
    require(set(keep)|old|set(reductions)==set(range(1,37)),'coverage')
    out=['# Equality inventory','','The first 14 reductions are in the earlier compression proof from the pinned '
         'archive. The other nine derive from the new rules, including two tests on reflexive equations. '
         'The 13 retained original schemes include the specializations in the text. The four new '
         'specializations and both reflexive tests appear in '+link('compress')+'. All 162 original '
         'equality targets remain open. The number in the third column counts original names with that signature.',
         '','| Signature | Status | Count | Representative |','|---|---|---:|---|']
    for i,g in enumerate(p['forms'],1):
        how='Retained' if i in keep else 'Earlier compression' if i in old else link(reductions[i])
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
    prev=p['previous']
    require(a['proved_iff']==prev['proved_iff'] and a['iffChecks']==prev['iffChecks'] and
            a['exactChecks']==[[n,src['targets'][n]] for n in p['targets']] and
            len(p['targets'])==162 and len(set(src['targets'].values()))==36 and
            len(src['names'])==50,'exact statements and logical counterparts')
    require((HERE/'equality-index.md').read_text()==render_index(p,src),'inventory')
    terms={n:(m,k) for n,m,k in a['entries']}
    types=dict(a['types'])
    paths={row['root']:row['deps'] for row in a['paths']}
    roots={r['name']:r for r in a['rows']}
    previous=prev['selection']
    repairs=previous['earlier']
    names=set(src['names'])|set(dict(p['logic']['axes']))
    require(terms.keys()==types.keys() and len(terms)==len(a['entries'])==a['declarations']==len(a['types'])
            and all(v.strip() for v in types.values()),'declaration inventory')
    require(names==paths.keys()==roots.keys() and len(names)==len(a['paths'])==len(a['rows'])==370,
            'root inventory')
    require(len(previous['iff'])==153 and len(repairs)==2 and
            set(terms).isdisjoint(p['old']),'historical exclusions')
    require(dict(a['axes'])=={n:[] for n in names} and len(a['axes'])==370,'axioms in repaired kernel')
    for n,r in roots.items():
        m,k=terms[n]
        d=paths[n]
        if n in src['names']:
            kind=src['names'][n]['kind']
            require(m=='Tags','new source ownership')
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
            set(a['owners'])<=set(a['source_imports'])|{'Recording','Repair','Logic','Strength','Tags','LegacyGenerated'} and
            a['excluded']==p['excluded'] and not set(a['owners'])&set(a['excluded']),'module list')
    closure=set().union(*(set(d) for d in paths.values()))
    require(len(closure)==len(a['legacy']) and closure==set(a['legacy']) and
            set(a['legacyOwners'])=={terms[n][0] for n in closure} and
            all(terms[n][0].split('.')[0] in ('Logic','Strength','Tags','LegacyGenerated','Repair','Concise','Init','Drk','Batteries','Mathlib')
                for n in closure),'direct closure')
    require(not set(terms)&{'propext','Classical.choice','Quot.sound','sorryAx'} and
            not any('LegacyCapture' in n for n in terms),'unexpected alias or axiom')
    require(not closure & {'funext','propext','Quot.sound','Classical.choice'},'extensionality')
    kinds=Counter(k for m,k in terms.values())
    require(kinds.keys()<={'definition','theorem','inductive','constructor','recursor'} and
            kinds['theorem']==a['proofs'] and a['theorems']==258+sum(v['kind']=='theorem' for v in src['names'].values()),'term kinds')
    ext={n:(m,k,types[n]) for n,(m,k) in terms.items() if m.startswith(('Drk.','Mathlib.','Batteries.'))}
    require(len(ext)==len(a['external']) and set(ext)<=closure and
            ext=={n:(m,k,t) for n,m,k,t in a['external']},'external terms')
    require(a['trust']==a['imports']==0 and a['control_rejected'] and 'Corrupted proof rejected' in log and
            f"Checked {a['checked']} declarations at trust level zero." in log and
            'Checked 2 exact proof replacements, 0 unchanged historical proofs and 0 statement-only declarations' in log and
            'All 370 roots have empty axiom lists after replay' in log and
            f"Replayed {a['declarations']} submitted declarations with {a['proofs']} proofs and "
            f"{len(a['generated'])} additional recursors" in log,'kernel evidence')
    require(len(a['memberships'])==3 and all(any(l.startswith(f"Verified {a['proofs']} {tag} memberships each")
            and l in log and 'universally under WholeComparison' in l for l in a['memberships'])
            for tag in PROMISES),'membership evidence')
    require('Compared 162 original equality statements including all binders' in log and
            'Restored one factored Fin numeral proof for structural comparison' in log,'interface comparison')
    def used(thm):
        return {n[len(NS):] for n in paths[NS+thm] if n.startswith(NS)}
    require({'reflection_exact','residual','involutive','simplify','double_test'}<=used('residual'),
            'reflection test')
    require({OLD+f'raw{i:02d}' for i in range(1,37)}<=set(paths[NS+'compress']) and
            {'certificate_exact','projective_exact','associative','list_nil','remove_rule','basis','extra'}<=used('compress'),
            'all original equations')
    require({'diagonal_exact','unrestricted_valid','distinct'}<=used('algebra_exact') and
            OLD+'nine_exact' in paths[NS+'algebra_exact'],'algebraic interpretation')
    tagged=[int(t) for t in re.findall('tagged% raw([0-9]{2})',(HERE/'Tags.lean').read_text())]
    require(sorted(tagged)==sorted(set(range(1,37))-{15,19,24,27,28}),'diagonal signatures')
    print(f"Verified the reduction of 162 targets to 13 original schemes plus two reflexive tests. "
          f"Checked replay records for {a['proofs']} theorems and {a['checked']} declarations.")
    return a

if __name__=='__main__':
    check()
