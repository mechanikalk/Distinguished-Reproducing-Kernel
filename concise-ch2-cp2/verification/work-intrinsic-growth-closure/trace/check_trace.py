"""Verify the archived replacement inventory, generated input, and recorded replay offline."""
import sys
from pathlib import Path
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
from replay_trace import (
    HERE, PIN, PROMISES, Counter, baseline, json, make_source, require, sha, sources,
)

PINS={
    'trace-input.txt': '6dc42fb2624da71ec2946a9cd07cb0bece9d3787b9e61fd2bcd88167ad000b06',
    'Trace.lean': '3b9f2466bb2b55e2383013bb9586fcefe955972e7e783f3c92d2ffeaef1dd8e6',
    'replay_trace.py': 'ebf7ce17bf2088c061ec3cb2c2570869e6a619d0a5521e26249b2f1e424c6a6e',
    'trace-replay.log': 'f0729ffa602d7e94b9ab2e60d295c72b9879d49cff3506a0b09b59442d1f37d7',
    'trace-audit.json': '2ad042a020cad1f588c8a929710f7ef2cf83b8c6dc84ca40b91822ed39623985',
}


def check():
    p=baseline()
    for name,digest in PINS.items():
        require(sha((HERE/name).read_bytes())==digest,'changed file '+name)
    a=json.loads((HERE/'trace-audit.json').read_bytes())
    log=(HERE/'trace-replay.log').read_text().splitlines()
    src=sources(p)
    require(a['prior']==PIN and
            a['sources']=={f:PINS[f] for f in ('Trace.lean','replay_trace.py')},'source checksums')
    text=make_source(p)
    require((HERE/'trace-input.txt').read_bytes()==text.encode() and sha(text.encode())==a['input_sha256'],
            'combined input')
    require(a['selection']==src and a['newly_proved']==sorted(src['proofs']) and
            a['reproduced']=={n:p['rows'][n]['statement'].strip() for n in src['proofs']},'historical comparison')
    terms={n:(m,k) for n,m,k in a['entries']}
    types=dict(a['types'])
    paths={row['root']:row['deps'] for row in a['paths']}
    roots={r['name']:r for r in a['rows']}
    repairs={**src['earlier'],**src['proofs']}
    names=set(src['names'])|repairs.keys()
    require(terms.keys()==types.keys() and len(terms)==len(a['entries'])==a['declarations']==len(a['types'])
            and all(v.strip() for v in types.values()),'declaration inventory')
    require(names==paths.keys()==roots.keys() and len(names)==len(a['paths'])==len(a['rows'])==61,
            'root inventory')
    require(len(src['proofs'])==18 and len(src['earlier'])==17 and
            set(terms)&p['old'].keys()==src['proofs'].keys(),'historical use')
    require(dict(a['axes'])=={n:[] for n in names} and len(a['axes'])==61,'axioms in repaired kernel')
    for n,r in roots.items():
        m,k=terms[n]
        d=paths[n]
        kind=src['names'][n]['kind'] if n in src['names'] else 'theorem'
        require(k==kind==r['kind'] and r['module']==m and r['type']==types[n] and
                r['is_theorem']==(kind=='theorem') and n in d and len(set(d))==len(d) and set(d)<=terms.keys(),n)
        if n in repairs:
            new=repairs[n]
            require(new in d and types[n]==types[new],n+' proof')
            if n in src['proofs']:
                require(terms[new]==('Trace','theorem') and
                        not set(paths[new])&src['proofs'].keys(),n+' replacement independence')
    require(len(terms)+len(a['generated'])==a['checked'] and
            len(set(a['generated']))==len(a['generated']) and
            set(a['generated']).isdisjoint(terms),'recursor inventory')
    require(set(a['owners'])=={m for m,k in terms.values()} and
            set(a['owners'])<=set(a['source_imports'])|{'Recording','Repair','Trace'} and
            a['excluded']==p['excluded'] and not set(a['owners'])&set(a['excluded']),'module list')
    closure=set().union(*(set(d) for d in paths.values()))
    require(len(closure)==len(a['legacy']) and closure==set(a['legacy']) and
            set(a['legacyOwners'])=={terms[n][0] for n in closure} and
            all(terms[n][0].split('.')[0] in ('Trace','Repair','Concise','Init','Drk','Batteries','Mathlib')
                for n in closure),'direct closure')
    require(not set(terms)&{'propext','Classical.choice','Quot.sound','sorryAx'} and
            not any('LegacyCapture' in n for n in terms),'unexpected alias or axiom')
    require({'WellFounded.Nat.fix','WellFounded.Nat.fix.go','Concise.TraceRepair.fuel'} <= closure and
            not closure & {'WellFounded.Nat.fix_eq','WellFounded.Nat.fix.go_congr','funext'},
            'pointwise recursion')
    kinds=Counter(k for m,k in terms.values())
    require(kinds.keys()<={'definition','theorem','inductive','constructor','recursor'} and
            kinds['theorem']==a['proofs'] and a['theorems']==59,'term kinds')
    ext={n:(m,k,types[n]) for n,(m,k) in terms.items() if m.startswith(('Drk.','Mathlib.','Batteries.'))}
    require(len(ext)==len(a['external']) and set(ext)<=closure and
            ext=={n:(m,k,t) for n,m,k,t in a['external']},'external terms')
    require(a['trust']==a['imports']==0 and a['control_rejected'] and 'Corrupted proof rejected' in log and
            f"Checked {a['checked']} declarations at trust level zero." in log and
            'Checked 35 exact proof replacements, 0 unchanged historical proofs and 0 statement-only declarations' in log and
            'All 61 roots have empty axiom lists after replay' in log and
            f"Replayed {a['declarations']} submitted declarations with {a['proofs']} proofs and "
            f"{len(a['generated'])} additional recursors" in log,'kernel evidence')
    require(len(a['memberships'])==3 and all(any(l.startswith(f"Verified {a['proofs']} {tag} memberships each")
            and l in log and 'universally under WholeComparison' in l for l in a['memberships'])
            for tag in PROMISES),'membership evidence')
    print(f"Verified the 18 newly proved trace results and saved kernel evidence for {a['proofs']} theorems.")
    return a


if __name__=='__main__':
    check()
