"""Offline consistency check. Imports only local scripts and Python's standard library."""
import gzip
from replay_types import (
    CORE, FILES, HERE, PIN, PROMISES, Counter, baseline, dump, external_index, json,
    make_source, require, sha, sources,
)
from graph_types import AX, analyze, masks, parse

PINS={
    "types-audit.json": "f433e89a62e27113923bdbcbd719166b37c96e64853617bb57245715abce1a4b",
    "types-blockers.json": "40c77c6ef7dc31d4baa265f1372d34bd0e02238a78e9cb3ac49244c41ea12a16",
    "types-external.md": "46ccc11273b1d0fbb56262fa11c37171e92f198ce1dac975bd994c4c9bb208ea",
    "types-graph.gz": "4c71e7c7ff4bc2e078744dc1f2a1179e1563ea2f1660859d43f0f87f2d7058cc",
    "types-index.md": "dee312308f108aa6ce3fa879bd26e41fe1ac042656df110fbf126c7805b21534",
    "types-input.txt": "bfb160e7c15099ff1ed5428c8611ef2b7e20e32b340c612fee4af51c4ebfae07",
    "types-replay.log": "36fba14f02fe1a5ae5f9eca18543ddd18c39654219b76b878c4e8fc27dd746ff"
}


def frontier(raw,rows):
    d,r=parse(raw)
    candidates={n for n,(k,ds,_) in d.items() if n.startswith('Drk.Logicality.NativeArithmetic.decode')
                and k=='theorem' and '._proof_' in n}
    preview=masks(d,r,set(CORE)|candidates)
    nearby={n for n in r if rows[n]['after'] and not preview[n]}
    theorems={n for n,v in d.items() if v[0]=='theorem'}
    quot={n for n,v in d.items() if v[0]=='quotient'}
    for n in quot:
        d[n]=('axiom',d[n][1],[])
    direct=masks(d,r,theorems)
    structural={n for n in r if rows[n]['after'] and not (set(direct[n]) & quot)}
    require(len(quot)==4 and len(candidates)==32 and len(nearby)==39 and len(structural)==40 and
            structural-nearby=={'Concise.CompatibleLogic.coordinateSubspace_empty._simp_1_3'},
            'direct quotient and decoder inventory')
    return sorted(candidates),sorted(nearby)


def index(a,rows,scope):
    src=a['selection']
    result=['# Exact historical type recovery','',
            'The [graph report](types-blockers.json) lists every affected constant directly '
            'mentioned in each historical statement, one shortest path per original axiom, '
            'and the remaining dependencies. The [kernel report](types-audit.json) gives '
            'the proof closure of each checked root and all 42 historical signatures.','']
    for title,group in [
        ('Original names with new proofs',sorted(set(src['replacements'])-set(CORE))),
        ('Original names whose old proof now checks',src['unchanged']),
        ('Checked statements awaiting proofs',sorted(src['inspect'])),
        ('Supporting theorem bodies replaced',sorted(CORE))]:
        result.extend(['## '+title,'','| Historical name | Proof or statement | Original type dependencies |',
                       '|---|---|---|'])
        for n in group:
            target=src['replacements'].get(n,src['inspect'].get(n))
            link='Original proof'
            if target:
                link='['+target.split('.')[-1]+'](Repair.lean#L'+str(src['names'][target])+')'
            axes=', '.join(rows[n]['paths']) if n in rows else 'Support'
            result.append('| '+chr(96)+n+chr(96)+' | '+link+' | '+axes+' |')
        result.append('')
    result.extend(['## Largest original direct dependencies','',
        'For each axiom, the table counts the original statements that directly mention the '
        'given constant with a dependency on that axiom. Columns overlap. The machine-readable '
        'report includes all names. This table gives the 20 most frequent starting points.',
        '', '| Original constant | Classical.choice | Quot.sound | propext |','|---|---:|---:|---:|'])
    frequencies=Counter(m for v in rows.values() for m in v['first'])
    for m,_ in frequencies.most_common(20):
        nums=[str(sum(ax in v['first'].get(m,[]) for v in rows.values())) for ax in AX]
        result.append('| '+chr(96)+m+chr(96)+' | '+' | '.join(nums)+' |')
    result.extend(['','## Decoder proofs for further investigation','',
        'These 32 historical proof bodies sit on every surviving axiom path for the 39 statements '
        'listed below. This is a graph calculation only. The proofs still need replacements.',''])
    result.extend('- '+chr(96)+n+chr(96) for n in scope[0])
    result.extend(['','### Statements affected',''])
    result.extend('- '+chr(96)+n+chr(96) for n in scope[1])
    return '\n'.join(result)+'\n'


def check():
    p=baseline()
    for name,digest in PINS.items():
        require(sha((HERE/name).read_bytes())==digest,'changed file '+name)
    a=json.loads((HERE/'types-audit.json').read_bytes())
    log=(HERE/'types-replay.log').read_text().splitlines()
    src=sources(p)
    require(a['prior']==PIN and
            a['sources']=={f:sha((HERE/f).read_bytes()) for f in (*FILES,'replay_types.py','graph_types.py')},
            'source checksums')
    text=make_source(p)
    require((HERE/'types-input.txt').read_bytes()==text.encode() and sha(text.encode())==a['input_sha256'],
            'combined input')
    src.pop('body')
    require(a['selection']==src and a['reproduced']=={n:p['rows'][n]['statement'].strip()
            for n in src['historical']},'historical comparison')
    raw=gzip.decompress((HERE/'types-graph.gz').read_bytes()).decode()
    rows=analyze(p,raw,CORE,src['historical'])
    require((HERE/'types-blockers.json').read_text()==dump(rows),'all graph paths')
    groups=Counter((tuple(v['after']),tuple(v['withoutTheoremBodies'])) for v in rows.values())
    require(groups=={(AX,AX[:1]):1438,(AX,AX[:2]):501,(AX,()):423,(AX,AX[1:2]):9,
                     (AX[1:],()):3,((),()):42},'group totals')
    require((HERE/'types-index.md').read_text()==index(a,rows,frontier(raw,rows)),'statement inventory')
    terms={n:(m,k) for n,m,k in a['entries']}
    types=dict(a['types'])
    paths={p['root']:p['deps'] for p in a['paths']}
    roots={r['name']:r for r in a['rows']}
    names=set(src['names'])|set(src['replacements'])|set(src['unchanged'])
    proven=set(src['historical'])-set(src['inspect'])
    require(terms.keys()==types.keys() and len(terms)==len(a['entries'])==a['declarations']==len(a['types'])==5901
            and all(v.strip() for v in types.values()),'declaration inventory')
    require(names==paths.keys()==roots.keys() and len(names)==len(a['paths'])==len(a['rows'])==102,
            'root inventory')
    require(len(proven)==15 and set(terms)&p['old'].keys()==proven,'historical use')
    require(dict(a['axes'])=={n:[] for n in names} and len(a['axes'])==102,'axioms in repaired kernel')
    for n,r in roots.items():
        m,k=terms[n]
        d=paths[n]
        kind='definition' if n in src['inspect'].values() else 'theorem'
        require(k==kind==r['kind'] and r['module']==m and r['type']==types[n] and
                r['is_theorem']==(kind=='theorem') and n in d and len(set(d))==len(d) and set(d)<=terms.keys(),n)
        if n in src['replacements']:
            new=src['replacements'][n]
            require(new in d and types[n]==types[new],n+' proof')
    require(len(terms)+len(a['generated'])==a['checked']==6036 and
            len(set(a['generated']))==len(a['generated'])==135 and
            set(a['generated']).isdisjoint(terms),'recursor inventory')
    require(set(a['owners'])=={m for m,k in terms.values()} and
            set(a['owners'])<=set(a['source_imports'])|{'Recording','Repair'} and
            a['excluded']==p['excluded'] and not set(a['owners'])&set(a['excluded']),'module list')
    closure=set().union(*(set(d) for d in paths.values()))
    require(len(closure)==len(a['legacy'])==1189 and closure==set(a['legacy']) and
            set(a['legacyOwners'])=={terms[n][0] for n in closure} and
            all(terms[n][0].split('.')[0] in ('Repair','Concise','Init','Drk','Batteries','Mathlib')
                for n in closure),'direct closure')
    require(not set(terms)&{'propext','Classical.choice','Quot.sound','sorryAx'} and
            not any('LegacyCapture' in n for n in terms),'unexpected alias or axiom')
    kinds=Counter(k for m,k in terms.values())
    require(kinds.keys()<={'definition','theorem','inductive','constructor','recursor'} and
            kinds['theorem']==a['proofs']==3831 and sum(terms[n][1]=='theorem' for n in closure)==313
            and a['theorems']==75,'term kinds')
    ext={n:(m,k,types[n]) for n,(m,k) in terms.items() if m.startswith(('Drk.','Mathlib.','Batteries.'))}
    require(len(ext)==len(a['external'])==275 and set(ext)<=closure and
            ext=={n:(m,k,t) for n,m,k,t in a['external']} and
            Counter(m.split('.')[0] for m,k,t in ext.values())=={'Drk':221,'Mathlib':50,'Batteries':4} and
            (HERE/'types-external.md').read_text()==external_index(a),'external terms')
    require(a['trust']==a['imports']==0 and a['control_rejected'] and 'Corrupted proof rejected' in log and
            'Checked 6036 declarations at trust level zero.' in log and
            'Checked 30 exact proof replacements, 4 unchanged historical proofs and 27 statement-only declarations' in log and
            'All 102 roots have empty axiom lists after replay' in log and
            'Replayed 5901 submitted declarations with 3831 proofs and 135 additional recursors' in log,
            'kernel evidence')
    require(len(a['memberships'])==3 and all(any(l.startswith(f"Verified {a['proofs']} {tag} memberships each")
            and l in log and 'universally under WholeComparison' in l for l in a['memberships'])
            for tag in PROMISES),'membership evidence')
    print('Verified all 2,416 historical dependency reports. Recovered 42 exact types including',
          '15 theorems under their original names. Checked evidence for 3,831 proofs and 275 external declarations.')
    return a


if __name__=='__main__':
    check()
