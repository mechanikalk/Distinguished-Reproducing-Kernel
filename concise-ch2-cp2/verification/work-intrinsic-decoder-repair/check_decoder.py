"""Offline proof inventory and historical signature check for Decoder.lean."""
from replay_decoder import (
    CORE, DEC, FORMER, FILES, HERE, PIN, PROMISES, Counter, baseline, external_index, json,
    make_source, require, sha, sources, re, NS,
)
from decoder_graph import frontier

PINS={
    "decoder-audit.json": "1844f2add63733a47826aed2b1efe7dc5ffcbc4d0c12a125c945e928219cf01d",
    "decoder-external.md": "86e5126b8174f25d2401273e4a23df89997e30a8220f5bb1a283920e283e35bd",
    "decoder-index.md": "65cc0547af5bba3cf1b4419e27a4d864babd24c41089c469c7bb061b2149493e",
    "decoder-input.txt": "80bac3d072a81992f2aaab46c45a60bf83736a87391d6056b18b4828b4ddaedc",
    "decoder-replay.log": "22d0e5d0015ec7d1245667e134674230de5812ad71bb3c318214dfcda11d6b22"
}

def index(a):
    src=a['selection']
    paths={r['root']:r['deps'] for r in a['paths']}
    out=['# Checked decoder statements','',
         'Each historical name is paired with its source in [Decoder.lean](Decoder.lean). '
         'The [kernel report](decoder-audit.json) includes each exact historical signature and '
         'the dependency set for every checked root. Probe rows carry statements only.','']
    for title,group in [
        ('Strict decreases under the 32 original names',DEC),
        ('Historical statements with new proofs',sorted(set(src['historical'])-set(src['inspect']))),
        ('Statement probes awaiting proofs',sorted(src['inspect'])),
        ('Reused support from the prior type audit',CORE)]:
        out.extend(['## '+title,'','| Historical name | Source | Dependency count |',
                    '|---|---|---:|'])
        for n in group:
            t=src['replacements'].get(n,src['inspect'].get(n))
            href='[{}](Decoder.lean#L{})'.format(t.split('.')[-1],src['names'][t])
            out.append('| '+chr(96)+n+chr(96)+' | '+href+' | '+str(len(paths.get(n,paths[t])))+' |')
        out.append('')
    return '\n'.join(out)+'\n'

def check():
    p=baseline()
    for name,digest in PINS.items():
        require(sha((HERE/name).read_bytes())==digest,'changed file '+name)
    a=json.loads((HERE/'decoder-audit.json').read_bytes())
    log=(HERE/'decoder-replay.log').read_text().splitlines()
    src=sources(p)
    require(a['prior']==PIN and
            a['sources']=={f:sha((HERE/f).read_bytes()) for f in (*FILES,'replay_decoder.py','decoder_graph.py')},
            'source checksums')
    text=make_source(p)
    require((HERE/'decoder-input.txt').read_bytes()==text.encode() and sha(text.encode())==a['input_sha256'],
            'combined input')
    src.pop('body')
    require(a['selection']==src and a['reproduced']=={n:p['rows'][n]['statement'].strip()
            for n in src['historical']},'historical comparison')
    require(frontier(p,FORMER)==(sorted(DEC),src['historical']),'scope from prior graph')
    require((HERE/'decoder-index.md').read_text()==index(a),'statement inventory')
    require(a['direct']==[NS+n for n in re.findall(r'^#print axioms (\w+)',(HERE/'Decoder.lean').read_text(),re.M)]
            and len(a['direct'])==38,'direct axiom reports')
    terms={n:(m,k) for n,m,k in a['entries']}
    types=dict(a['types'])
    paths={p['root']:p['deps'] for p in a['paths']}
    roots={r['name']:r for r in a['rows']}
    names=set(src['names'])|set(src['replacements'])|set(src['unchanged'])
    proven=set(src['historical'])-set(src['inspect'])
    require(terms.keys()==types.keys() and len(terms)==len(a['entries'])==a['declarations']==len(a['types'])==6028
            and all(v.strip() for v in types.values()),'declaration inventory')
    require(names==paths.keys()==roots.keys() and len(names)==len(a['paths'])==len(a['rows'])==176,
            'root inventory')
    require(len(proven)==18 and set(terms)&p['old'].keys()==proven,'historical use')
    require(dict(a['axes'])=={n:[] for n in names} and len(a['axes'])==176,'axioms in repaired kernel')
    for n,r in roots.items():
        m,k=terms[n]
        d=paths[n]
        kind='definition' if n in src['names'] and (HERE/'Decoder.lean').read_text().splitlines()[src['names'][n]-1].startswith('def ') else 'theorem'
        require(k==kind==r['kind'] and r['module']==m and r['type']==types[n] and
                r['is_theorem']==(kind=='theorem') and n in d and len(set(d))==len(d) and set(d)<=terms.keys(),n)
        if n in src['replacements']:
            new=src['replacements'][n]
            require(new in d and types[n]==types[new],n+' proof')
    require(len(terms)+len(a['generated'])==a['checked']==6139 and
            len(set(a['generated']))==len(a['generated'])==111 and
            set(a['generated']).isdisjoint(terms),'recursor inventory')
    require(set(a['owners'])=={m for m,k in terms.values()} and
            set(a['owners'])<=set(a['source_imports'])|{'Recording','Repair'} and
            a['excluded']==p['excluded'] and not set(a['owners'])&set(a['excluded']),'module list')
    closure=set().union(*(set(d) for d in paths.values()))
    require(len(closure)==len(a['legacy'])==1315 and closure==set(a['legacy']) and
            set(a['legacyOwners'])=={terms[n][0] for n in closure} and
            all(terms[n][0].split('.')[0] in ('Repair','Concise','Init','Drk','Batteries','Mathlib')
                for n in closure),'direct closure')
    require(not set(terms)&{'propext','Classical.choice','Quot.sound','sorryAx'} and
            not any('LegacyCapture' in n for n in terms),'unexpected alias or axiom')
    kinds=Counter(k for m,k in terms.values())
    require(kinds.keys()<={'definition','theorem','inductive','constructor','recursor'} and
            kinds['theorem']==a['proofs']==3944 and sum(terms[n][1]=='theorem' for n in closure)==426
            and a['theorems']==151,'term kinds')
    ext={n:(m,k,types[n]) for n,(m,k) in terms.items() if m.startswith(('Drk.','Mathlib.','Batteries.'))}
    require(len(ext)==len(a['external'])==265 and set(ext)<=closure and
            ext=={n:(m,k,t) for n,m,k,t in a['external']} and
            Counter(m.split('.')[0] for m,k,t in ext.values())=={'Drk':258,'Mathlib':3,'Batteries':4} and
            (HERE/'decoder-external.md').read_text()==external_index(a),'external terms')
    require(a['trust']==a['imports']==0 and a['control_rejected'] and 'Corrupted proof rejected' in log and
            'Checked 6139 declarations at trust level zero.' in log and
            'Checked 68 exact proof replacements, 0 unchanged historical proofs and 21 statement-only declarations' in log and
            'All 176 roots have empty axiom lists after replay' in log and
            'Replayed 6028 submitted declarations with 3944 proofs and 111 additional recursors' in log,
            'kernel evidence')
    require(len(a['memberships'])==3 and all(any(l.startswith(f"Verified {a['proofs']} {tag} memberships each")
            and l in log and 'universally under WholeComparison' in l for l in a['memberships'])
            for tag in PROMISES),'membership evidence')
    print('Verified 32 decoder replacements, 39 exact historical signatures,',len(proven),
          'historical proofs and the audit of',a['proofs'],'replayed proofs.')
    return a


if __name__=='__main__':
    check()
