"""Offline check of the archived replacement replay. No Lean or upstream files needed."""
from collections import Counter
import json
from replay_replace import (
    FILES, HERE, PIN, PROMISES, baseline, external_index, index, make_source,
    require, sha, sources,
)

PINS = {
    "replace-audit.json": "5072d9dba80fc9e4c7be9fdbfe11045177ea4dd09ad8ad69f8582e3f65e16f88",
    "replace-external.md": "895cc9164caabe4d3360ecaaf260b06a87879ddd2e0c80ddfe62f7d0d96b9987",
    "replace-history.json": "471a59872aba51a8cdae4fdeef9ec0d1626296ebaecbdf41b3b5591b1ca4bddd",
    "replace-index.md": "8a2ea1dcd2f737a4002b17828fc2e79442b955693bfbe7450ddadd65003bfd86",
    "replace-input.txt": "51e36e88ea22c05929005da75853a9639b0bbf654d8b157c57b403e00651fa92",
    "replace-replay.log": "abb0baf5d86a330c95059009187df5e1ff0f237360734ebea567619f862fea8c"
}


def read(f):
    return json.loads((HERE/f).read_bytes())


def check():
    prior=baseline()
    for name,d in PINS.items():
        require(sha((HERE/name).read_bytes())==d,'changed file '+name)
    a=read('replace-audit.json')
    h=read('replace-history.json')
    source=(HERE/'replace-input.txt').read_bytes()
    log=(HERE/'replace-replay.log').read_text().splitlines()
    declarations,targets,missing,printed,imports,_=sources(prior)
    require(a['sources']=={f:sha((HERE/f).read_bytes()) for f in (*FILES,'replay_replace.py')},'source checksums')
    require(h['archive']==PIN and h['declarations']==declarations and h['imports']==imports and
            h['remaining']==missing and h['printed']==printed and set(imports)<=set(a['source_imports']),
            'source declarations')
    require(h['original']=={n:prior['rows'][n] for n in targets} and
            h['reproduced']=={n:prior['rows'][n]['statement'].strip() for n in targets},
            'archived signatures')
    require(source==make_source(prior).encode() and sha(source)==a['input_sha256'] and
            sha((HERE/'replace-history.json').read_bytes())==a['history_sha256'],'reconstructed Lean input')
    require(len(a['restored'])==len(targets)==35 and dict(a['restored'])==targets and
            'Compared 35 original theorem types and universe parameters' in log and
            'Restored 35 original names by the new proof constants' in log,'restore original statements')
    roots={r['name']:r for r in a['rows']}
    require(len(roots)==len(a['rows'])==a['theorems']==70 and roots.keys()==declarations.keys()
            and 'Verified 70 declarations including 70 theorem roots in 3 modules' in log,'theorem inventory')
    terms={n:(m,k) for n,m,k in a['entries']}
    types=dict(a['types'])
    paths={p['root']:p['deps'] for p in a['paths']}
    require(terms.keys()==types.keys() and
            len(terms)==len(a['entries'])==a['declarations']==len(a['types'])==5875 and
            all(v.strip() for v in types.values()),'complete declaration types')
    require(paths.keys()==roots.keys() and len(paths)==len(a['paths']),'paths')
    for n,r in roots.items():
        module='Replace.'+declarations[n]['file'][:-5]
        deps=paths[n]
        require(terms[n]==(module,'theorem') and r['module']==module and r['type']==types[n] and
                r['is_theorem'] and r['kind']=='theorem' and not r['axioms'] and
                len(deps)==len(set(deps)) and n in deps and set(deps)<=terms.keys(), n)
    require(len(terms)+len(a['generated'])==a['checked']==5987 and
            len(set(a['generated']))==len(a['generated'])==112 and
            set(a['generated']).isdisjoint(terms),'recursor inventory')
    require(set(a['owners'])=={m for m,k in terms.values()} and
            set(a['owners'])<=set(a['source_imports'])|{'Recording','Replace.Cubic','Replace.Native','Replace.Scope'}
            and a['excluded']==prior['excluded'] and not set(a['owners'])&set(a['excluded']),'module list')
    closure=set().union(*(set(d) for d in paths.values()))
    require(len(closure)==len(a['legacy'])==1185 and closure==set(a['legacy']) and
            set(a['legacyOwners'])=={terms[n][0] for n in closure} and
            all(terms[n][0].split('.')[0] in ('Replace','Concise','Init','Drk','Batteries','Mathlib')
                for n in closure),'dependency overlap')
    require(not set(terms)&{'propext','Classical.choice','Quot.sound','sorryAx'} and
            not set(terms)&prior['old'].keys() and not any('LegacyCapture' in n for n in terms),'old proof or axiom')
    kinds=Counter(k for m,k in terms.values())
    require(kinds.keys()<={'definition','theorem','inductive','constructor','recursor','opaque'} and
            kinds['theorem']==a['proofs']==3955 and sum(terms[n][1]=='theorem' for n in closure)==456,'term kinds')
    ext={n:(m,k,types[n]) for n,(m,k) in terms.items() if m.startswith(('Drk.','Mathlib.','Batteries.'))}
    require(len(ext)==len(a['external'])==212 and set(ext)<=closure and
            ext=={n:(m,k,t) for n,m,k,t in a['external']} and
            Counter(m.split('.')[0] for m,k,t in ext.values())=={'Drk':203,'Mathlib':5,'Batteries':4},
            'external terms')
    require((HERE/'replace-external.md').read_text()==external_index(a) and
            (HERE/'replace-index.md').read_text()==index(a,h),'document contents')
    require(a['trust']==a['imports']==0 and a['control_rejected'] and 'Corrupted proof rejected' in log and
            'Checked 5987 declarations at trust level zero.' in log and
            'Replayed 5875 submitted declarations with 3955 proofs and 112 additional recursors' in log,
            'kernel evidence')
    require(len(a['memberships'])==3 and all(any(l.startswith(f"Verified {a['proofs']} {tag} memberships each")
            and l in log and 'universally under WholeComparison' in l for l in a['memberships'])
            for tag in PROMISES),'membership evidence')
    print('Verified saved replacement evidence for 35 original names, 70 theorems and',
          '3,955 proofs with recording support. All 212 external declarations are indexed.')
    return a


if __name__=='__main__':
    check()

