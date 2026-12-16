"""Offline check of the archived replacement replay. No Lean or upstream files needed."""
from collections import Counter
import json
from replay_helpers import (
    FILES, HERE, PIN, PROMISES, baseline, external_index, index, make_source,
    require, sha, sources,
)

PINS = {
    "helpers-audit.json": "6822b77a26631e3eaf1c33dc4c93dcc402afbaf2a88c41c25484d01afcfcd307",
    "helpers-external.md": "a9bb5d9af02a4b1928676408264dfaf61447348cf10fa8892d26bdc234691719",
    "helpers-history.json": "ef000baf46f00abed67ed7b059fec65d02bd1a6a3d8a51509d77e9b4760491b1",
    "helpers-index.md": "2e91f3afc6e0796edea4f50e27bcb39e5976903bbb97721e3f0dd0f290198a0a",
    "helpers-input.txt": "cbf13e07c2271999be5987020c78dcd88c094c94f711763b91d2bbfac5b557c0",
    "helpers-replay.log": "4f2b1e3a15b7b1df9760024a43daa5d6a000f9afe2a8f9e3d5beb35d9c4f578f"
}


def read(f):
    return json.loads((HERE/f).read_bytes())


def check():
    prior=baseline()
    for name,d in PINS.items():
        require(sha((HERE/name).read_bytes())==d,'changed file '+name)
    a=read('helpers-audit.json')
    h=read('helpers-history.json')
    source=(HERE/'helpers-input.txt').read_bytes()
    log=(HERE/'helpers-replay.log').read_text().splitlines()
    declarations,targets,missing,printed,imports,_=sources(prior)
    require(a['sources']=={f:sha((HERE/f).read_bytes()) for f in (*FILES,'replay_helpers.py')},'source checksums')
    require(h['archive']==PIN and h['declarations']==declarations and h['imports']==imports and
            h['remaining']==missing and h['printed']==printed and set(imports)<=set(a['source_imports']),
            'source declarations')
    require(h['original']=={n:prior['rows'][n] for n in targets} and
            h['unresolved']=={n:prior['rows'][n] for n in missing} and
            h['reproduced']=={n:prior['rows'][n]['statement'].strip() for n in prior['names']} and
            len(missing)==153 and sum(n.endswith('.injEq') for n in missing)==6 and
            'Found 153 outstanding equalities of propositions with distinct sides' in log,
            'archived signatures')
    require(source==make_source(prior).encode() and sha(source)==a['input_sha256'] and
            sha((HERE/'helpers-history.json').read_bytes())==a['history_sha256'],'reconstructed Lean input')
    require(len(a['restored'])==len(targets)==112 and dict(a['restored'])==targets and
            'Compared 112 original theorem types and universe parameters' in log and
            'Restored 112 original names by the new proof constants' in log,'restore original statements')
    roots={r['name']:r for r in a['rows']}
    require(len(roots)==len(a['rows'])==a['theorems']==116 and roots.keys()==declarations.keys()
            and 'Verified 116 declarations including 116 theorem roots in 1 modules' in log,'theorem inventory')
    terms={n:(m,k) for n,m,k in a['entries']}
    types=dict(a['types'])
    paths={p['root']:p['deps'] for p in a['paths']}
    require(terms.keys()==types.keys() and
            len(terms)==len(a['entries'])==a['declarations']==len(a['types'])==5742 and
            all(v.strip() for v in types.values()),'complete declaration types')
    require(paths.keys()==roots.keys() and len(paths)==len(a['paths']),'paths')
    for n,r in roots.items():
        module='Replace.'+declarations[n]['file'][:-5]
        deps=paths[n]
        require(terms[n]==(module,'theorem') and r['module']==module and r['type']==types[n] and
                r['is_theorem'] and r['kind']=='theorem' and not r['axioms'] and
                len(deps)==len(set(deps)) and n in deps and set(deps)<=terms.keys(), n)
    require(len(terms)+len(a['generated'])==a['checked']==5884 and
            len(set(a['generated']))==len(a['generated'])==142 and
            set(a['generated']).isdisjoint(terms),'recursor inventory')
    require(set(a['owners'])=={m for m,k in terms.values()} and
            set(a['owners'])<=set(a['source_imports'])|{'Recording','Replace.Helpers'}
            and a['excluded']==prior['excluded'] and not set(a['owners'])&set(a['excluded']),'module list')
    closure=set().union(*(set(d) for d in paths.values()))
    require(len(closure)==len(a['legacy'])==1032 and closure==set(a['legacy']) and
            set(a['legacyOwners'])=={terms[n][0] for n in closure} and
            all(terms[n][0].split('.')[0] in ('Replace','Concise','Init','Drk','Batteries','Mathlib')
                for n in closure),'dependency overlap')
    require(not set(terms)&{'propext','Classical.choice','Quot.sound','sorryAx'} and
            not set(terms)&prior['old'].keys() and not any('LegacyCapture' in n for n in terms),'old proof or axiom')
    kinds=Counter(k for m,k in terms.values())
    require(kinds.keys()<={'definition','theorem','inductive','constructor','recursor','opaque'} and
            kinds['theorem']==a['proofs']==3858 and sum(terms[n][1]=='theorem' for n in closure)==341,'term kinds')
    ext={n:(m,k,types[n]) for n,(m,k) in terms.items() if m.startswith(('Drk.','Mathlib.','Batteries.'))}
    require(len(ext)==len(a['external'])==57 and set(ext)<=closure and
            ext=={n:(m,k,t) for n,m,k,t in a['external']} and
            Counter(m.split('.')[0] for m,k,t in ext.values())=={'Drk':27,'Mathlib':27,'Batteries':3},
            'external terms')
    scopes=Counter(tuple(sorted({ext[d][0].split('.')[0] for d in paths[n] if d in ext}))
                   for n in targets.values())
    require(scopes=={():55,('Mathlib',):33,('Drk',):13,('Batteries','Mathlib'):11},
            'external scopes')
    require(Counter(tuple(t['axioms']) for t in h['original'].values())==
            {('propext',):69,('Quot.sound','propext'):41,('Classical.choice','Quot.sound','propext'):2},
            'original axiom counts')
    require((HERE/'helpers-external.md').read_text()==external_index(a) and
            (HERE/'helpers-index.md').read_text()==index(a,h),'document contents')
    require(a['trust']==a['imports']==0 and a['control_rejected'] and 'Corrupted proof rejected' in log and
            'Checked 5884 declarations at trust level zero.' in log and
            'Replayed 5742 submitted declarations with 3858 proofs and 142 additional recursors' in log,
            'kernel evidence')
    require(len(a['memberships'])==3 and all(any(l.startswith(f"Verified {a['proofs']} {tag} memberships each")
            and l in log and 'universally under WholeComparison' in l for l in a['memberships'])
            for tag in PROMISES),'membership evidence')
    print('Verified saved replacement evidence for 112 original names, 116 theorems and',
          '3,858 proofs with recording support. All 57 external declarations are indexed.')
    return a


if __name__=='__main__':
    check()

