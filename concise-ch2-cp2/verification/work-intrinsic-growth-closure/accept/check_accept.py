"""Check the saved replay offline against the 21 previously unproved historical types."""
from replay_accept import (
    SUPPORT, FILES, HERE, PIN, PROMISES, Counter, baseline, external_index, json,
    make_source, require, sha, sources, NS,
)

PINS={
    "accept-audit.json": "0f4b313799dcadaa730654ca083053e590aec1fe5ca903899b07674ce2a217db",
    "accept-external.md": "20f85861f6a1879c2480dccdb6c013e437650f3a7eecc8d6f78f368664f6665b",
    "accept-index.md": "69de460651e314a7a0e49998daccf294c5c9dd80cd5d66dc2bafa31c46902b2b",
    "accept-input.txt": "f489531ed459a2d2725c4a5963a3bfc04ffd03d9202f8be28ac5e87ad24fab0c",
    "accept-replay.log": "75ed2c23842347b329bd541836f0c3d4d7806b64ae5cfa9f4512705a4ee55186"
}


def index(a):
    src=a['selection']
    paths={row['root']:row['deps'] for row in a['paths']}
    out=['# Historical acceptance proofs','',
         'The previous decoder audit stored each of these 21 types without a proof. '
         'All are now theorems checked under their original qualified names. The '
         '[kernel report](accept-audit.json) records their exact printed signatures '
         'in '+chr(96)+'reproduced'+chr(96)+' and lists the historical names in '+
         chr(96)+'newly_proved'+chr(96)+'. Counts include each theorem itself.','',
         '| Historical theorem | New proof | Dependencies |','|---|---|---:|']
    for n in a['newly_proved']:
        new=src['replacements'][n]
        info=src['names'][new]
        href='[{}]({}#L{})'.format(new.split('.')[-1],info['file'],info['line'])
        out.append('| '+chr(96)+n+chr(96)+' | '+href+' | '+str(len(paths[n]))+' |')
    out.extend(['','## Earlier supporting proofs','',
        'These 42 proof replacements were already checked by earlier work. '
        'Each appears again in the [combined Lean input](accept-input.txt).','',
        '| Historical name | Reused proof | Dependencies |','|---|---|---:|'])
    for n in sorted(SUPPORT):
        out.append('| '+chr(96)+n+chr(96)+' | '+chr(96)+src['replacements'][n]+chr(96)+
                   ' | '+str(len(paths[n]))+' |')
    return '\n'.join(out)+'\n'


def check():
    p=baseline()
    for name,digest in PINS.items():
        require(sha((HERE/name).read_bytes())==digest,'changed file '+name)
    a=json.loads((HERE/'accept-audit.json').read_bytes())
    log=(HERE/'accept-replay.log').read_text().splitlines()
    src=sources(p)
    require(a['prior']==PIN and
            a['sources']=={f:sha((HERE/f).read_bytes()) for f in (*FILES,'replay_accept.py','archive.py')},
            'source checksums')
    text=make_source(p)
    require((HERE/'accept-input.txt').read_bytes()==text.encode() and sha(text.encode())==a['input_sha256'],
            'combined input')
    src.pop('body')
    require(a['selection']==src and a['reproduced']=={n:p['rows'][n]['statement'].strip()
            for n in src['historical']},'historical comparison')
    require(a['newly_proved']==src['historical']==p['targets'] and len(p['targets'])==21,
            'all previous statement-only names')
    require((HERE/'accept-index.md').read_text()==index(a),'statement inventory')
    terms={n:(m,k) for n,m,k in a['entries']}
    types=dict(a['types'])
    paths={p['root']:p['deps'] for p in a['paths']}
    roots={r['name']:r for r in a['rows']}
    names=set(src['names'])|set(src['replacements'])
    proven=set(src['historical'])
    require(terms.keys()==types.keys() and len(terms)==len(a['entries'])==a['declarations']==len(a['types'])==6181
            and all(v.strip() for v in types.values()),'declaration inventory')
    require(names==paths.keys()==roots.keys() and len(names)==len(a['paths'])==len(a['rows'])==184,
            'root inventory')
    require(len(proven)==21 and set(terms)&p['old'].keys()==proven,'historical use')
    require(dict(a['axes'])=={n:[] for n in names} and len(a['axes'])==184,'axioms in repaired kernel')
    for n,r in roots.items():
        m,k=terms[n]
        d=paths[n]
        kind='definition' if n in src['names'] and not src['names'][n]['theorem'] else 'theorem'
        require(k==kind==r['kind'] and r['module']==m and r['type']==types[n] and
                r['is_theorem']==(kind=='theorem') and n in d and len(set(d))==len(d) and set(d)<=terms.keys(),n)
        if n in src['replacements']:
            new=src['replacements'][n]
            require(new in d and types[n]==types[new],n+' proof')
    require(len(terms)+len(a['generated'])==a['checked']==6295 and
            len(set(a['generated']))==len(a['generated'])==114 and
            set(a['generated']).isdisjoint(terms),'recursor inventory')
    require(set(a['owners'])=={m for m,k in terms.values()} and
            set(a['owners'])<=set(a['source_imports'])|{'Recording','AcceptPrior','AcceptTree','Accept'} and
            a['excluded']==p['excluded'] and not set(a['owners'])&set(a['excluded']),'module list')
    closure=set().union(*(set(d) for d in paths.values()))
    require(len(closure)==len(a['legacy'])==1492 and closure==set(a['legacy']) and
            set(a['legacyOwners'])=={terms[n][0] for n in closure} and
            all(terms[n][0].split('.')[0] in ('AcceptPrior','AcceptTree','Accept','Concise','Init','Drk','Batteries','Mathlib')
                for n in closure),'direct closure')
    require(not set(terms)&{'propext','Classical.choice','Quot.sound','sorryAx'} and
            not any('LegacyCapture' in n for n in terms),'unexpected alias or axiom')
    kinds=Counter(k for m,k in terms.values())
    require(kinds.keys()<={'definition','theorem','inductive','constructor','recursor'} and
            kinds['theorem']==a['proofs']==4080 and sum(terms[n][1]=='theorem' for n in closure)==584
            and a['theorems']==174,'term kinds')
    ext={n:(m,k,types[n]) for n,(m,k) in terms.items() if m.startswith(('Drk.','Mathlib.','Batteries.'))}
    require(len(ext)==len(a['external'])==282 and set(ext)<=closure and
            ext=={n:(m,k,t) for n,m,k,t in a['external']} and
            Counter(m.split('.')[0] for m,k,t in ext.values())=={"Batteries":4,"Mathlib":5,"Drk":273} and
            (HERE/'accept-external.md').read_text()==external_index(a),'external terms')
    require(a['trust']==a['imports']==0 and a['control_rejected'] and 'Corrupted proof rejected' in log and
            'Checked 6295 declarations at trust level zero.' in log and
            'Checked 63 proof replacements with exact types, universe parameters and original names' in log and
            'All 184 roots have empty axiom lists after replay' in log and
            'Replayed 6181 submitted declarations with 4080 proofs and 114 additional recursors' in log,
            'kernel evidence')
    require(len(a['memberships'])==3 and all(any(l.startswith(f"Verified {a['proofs']} {tag} memberships each")
            and l in log and 'universally under WholeComparison' in l for l in a['memberships'])
            for tag in PROMISES),'membership evidence')
    print('Verified all 21 exact historical acceptance proofs and audit of',a['proofs'],'replayed proofs.')
    return a


if __name__=='__main__':
    check()
