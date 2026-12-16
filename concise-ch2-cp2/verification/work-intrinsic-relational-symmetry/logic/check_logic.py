"""Check recorded evidence without running Lean. Requires the pinned parent archive."""
import sys
from pathlib import Path
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parent))
from replay_logic import HERE,PIN,PROMISES,Counter,baseline,json,make_source,require,sha,sources,NS

PINS = {
    'Strength.lean': 'e6bd7d08df49a4e46db678d6a08ef2529911f3a95625ac4fb264d5ec9c0fd771',
    'replay_logic.py': 'a0cac210b94b78a7559bf553320b52ed9ff8e73c9d8f19b19e87f99ab2d60513',
    'logic-input.txt': '797e03f44d0ca0d54964b4b23a4857a83c514533a2efe81ad7e6a1bca8a04432',
    'logic-audit.json': 'f4cdf944ac456008ab380a0d39692fe4083cb442d448a7a8240e824d4fea4db0',
    'logic-replay.log': '0e753d96bd8b04497e103794a60a80b33522221210789016cc34628d96ff2160',
}

def render_index(p,src):
    def link(name,label):
        return f"[{label}](Strength.lean#L{src['names'][NS+name]['line']})"
    proofs={2:'three_exact',3:'four_exact',4:'product_exact',5:'numeric_exact',6:'numeric_exact',7:'numeric_exact',
            8:'product_negation',9:'star_rule',14:'atom_rule',20:'mem_refutation',26:'cons_rule',
            29:'neg_rule',30:'boolean_or',35:'vector_equality'}
    out=['# Original proposition equalities', '',
         'All 162 historical proof targets remain open. Each row lists one representative of a group with the same '
         'type. The reduced family retains 22 statements at their original levels. The proof links show how the '
         'remaining 14 statements follow from that family. A conditional implication receives no proof credit '
         'for the historical target.', '',
         '| Type | Representative | Names | Reduction |',
         '|---|---|---:|---|']
    for i,group in enumerate(p['forms'],1):
        name=f'raw{i:02d}'
        require((NS+name in src['retained'])==(i not in proofs),'classification')
        status=link(proofs[i],'From retained statements') if i in proofs else 'Retained'
        out.append(f"| {link(name,name)} | `{group[0]}` | {len(group)} | {status} |")
    out+=['','## All historical names','',
          'The final column records the earlier biconditional proof status, separately from proposition equality. '
          'The present supplement proves a joint equivalence for the nine pending entries.', '',
          '| Historical name | Type | Biconditional |','|---|---|---|']
    proved=set(p['previous']['proved_iff'])
    for n in p['targets']:
        name=src['targets'][n].split('.')[-1]
        status='Proved' if n in proved else 'Pending'
        out.append(f'| `{n}` | {link(name,name)} | {status} |')
    return '\n'.join(out)+'\n'


def check():
    p=baseline()
    for name,digest in PINS.items():
        require(sha((HERE/name).read_bytes())==digest,'changed file '+name)
    a=json.loads((HERE/'logic-audit.json').read_bytes())
    log=(HERE/'logic-replay.log').read_text().splitlines()
    src=sources(p)
    require(a['prior']==PIN and
            a['sources']=={f:PINS[f] for f in ('Strength.lean','replay_logic.py')},'source checksums')
    text=make_source(p)
    require((HERE/'logic-input.txt').read_bytes()==text.encode() and sha(text.encode())==a['input_sha256'],
            'combined input')
    require(a['selection']==src and a['newly_proved']==[] and
            a['reproduced']=={n:p['rows'][n]['statement'].strip() for n in p['targets']},'historical comparison')
    prev=p['previous']
    require(a['proved_iff']==prev['proved_iff'] and a['iffChecks']==prev['iffChecks'] and
            a['exactChecks']==[[n,src['targets'][n]] for n in p['targets']] and
            len(p['targets'])==162 and len(set(src['targets'].values()))==36 and
            len(src['names'])==103,'exact statements and logical counterparts')
    require((HERE/'logic-index.md').read_text()==render_index(p,src),'inventory')
    terms={n:(m,k) for n,m,k in a['entries']}
    types=dict(a['types'])
    paths={row['root']:row['deps'] for row in a['paths']}
    roots={r['name']:r for r in a['rows']}
    previous=prev['selection']
    repairs=previous['earlier']
    names=set(src['names'])|set(dict(prev['axes']))
    require(terms.keys()==types.keys() and len(terms)==len(a['entries'])==a['declarations']==len(a['types'])
            and all(v.strip() for v in types.values()),'declaration inventory')
    require(names==paths.keys()==roots.keys() and len(names)==len(a['paths'])==len(a['rows'])==320,
            'root inventory')
    require(len(previous['iff'])==153 and len(repairs)==2 and
            set(terms).isdisjoint(p['old']),'historical exclusions')
    require(dict(a['axes'])=={n:[] for n in names} and len(a['axes'])==320,'axioms in repaired kernel')
    for n,r in roots.items():
        m,k=terms[n]
        d=paths[n]
        if n in src['names']:
            kind=src['names'][n]['kind']
            require(m=='Strength','new source ownership')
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
            set(a['owners'])<=set(a['source_imports'])|{'Recording','Repair','Logic','Strength','LegacyGenerated'} and
            a['excluded']==p['excluded'] and not set(a['owners'])&set(a['excluded']),'module list')
    closure=set().union(*(set(d) for d in paths.values()))
    require(len(closure)==len(a['legacy']) and closure==set(a['legacy']) and
            set(a['legacyOwners'])=={terms[n][0] for n in closure} and
            all(terms[n][0].split('.')[0] in ('Logic','Strength','LegacyGenerated','Repair','Concise','Init','Drk','Batteries','Mathlib')
                for n in closure),'direct closure')
    require(not set(terms)&{'propext','Classical.choice','Quot.sound','sorryAx'} and
            not any('LegacyCapture' in n for n in terms),'unexpected alias or axiom')
    require(not closure & {'funext','propext','Quot.sound','Classical.choice'},'extensionality')
    kinds=Counter(k for m,k in terms.values())
    require(kinds.keys()<={'definition','theorem','inductive','constructor','recursor'} and
            kinds['theorem']==a['proofs'] and a['theorems']==208+sum(v['kind']=='theorem' for v in src['names'].values()),'term kinds')
    ext={n:(m,k,types[n]) for n,(m,k) in terms.items() if m.startswith(('Drk.','Mathlib.','Batteries.'))}
    require(len(ext)==len(a['external']) and set(ext)<=closure and
            ext=={n:(m,k,t) for n,m,k,t in a['external']},'external terms')
    require(a['trust']==a['imports']==0 and a['control_rejected'] and 'Corrupted proof rejected' in log and
            f"Checked {a['checked']} declarations at trust level zero." in log and
            'Checked 2 exact proof replacements, 0 unchanged historical proofs and 0 statement-only declarations' in log and
            'All 320 roots have empty axiom lists after replay' in log and
            f"Replayed {a['declarations']} submitted declarations with {a['proofs']} proofs and "
            f"{len(a['generated'])} additional recursors" in log,'kernel evidence')
    require(len(a['memberships'])==3 and all(any(l.startswith(f"Verified {a['proofs']} {tag} memberships each")
            and l in log and 'universally under WholeComparison' in l for l in a['memberships'])
            for tag in PROMISES),'membership evidence')
    require('Compared 162 original equality statements including all binders' in log and
            'Restored one factored Fin numeral proof for structural comparison' in log,'interface comparison')
    def used(thm):
        return {n[len(NS):] for n in paths[NS+thm] if n.startswith(NS)}
    require({'collapseGroup','decisionGroup','inverse_exact','division_exact','nine'}<=used('nine_exact'),
            'both test groups required')
    require({f'raw{i:02d}' for i in range(1,37)}<=used('compression') and
            {'compression','pointwise','propEquality','historical'}<=used('historical_relative'),'full statement set')
    require(not any(k.startswith('Concise.LogicalStrength.') for k in set(terms)&set(p['old'])),'old helper use')
    print(f"Verified reductions for 162 original signatures and 9 open biconditionals. "
          f"Checked replay records for {a['proofs']} theorems and {a['checked']} declarations.")
    return a


if __name__=='__main__':
    check()
