"""Validate saved kernel evidence and recompute exact graph partitions offline."""
import replay_boundary as boundary
from replay_quotient import (
    SUPPORT, FILES, HERE, PIN, PROMISES, Counter, baseline, external_index, json,
    make_source, require, sha, sources, SOLE,
)
import survey
import gzip

PINS={
    "Bottom.lean": "89fbd912e9b5b041807ee32ae862c32f23dc8835cce0058c697196db6271665e",
    "Boundary.lean": "52cd025a1c1a5e1e482b7a6a7b832d0d52c2c0eb33a5404572a94fe94f901500",
    "archive.py": "2c365660345e427523f680a789f4639e774cbe50bf8171f5262489aa5d3860ad",
    "boundary-audit.json": "24614a1e2ef68c52268923be5ab73f2a5009fee6a3215b77c3c944e9521191e8",
    "boundary-input.txt": "53cbd9f233a6a528dedc8cb4f3210d6ab3c5d9a196b10d98f858f5cbc900d970",
    "quotient-audit.json": "424d214221500bcc8b9e7281c9f1fa2f30c133829f9b56f4ea06427d97077c8b",
    "quotient-external.md": "3de57aab347b0613231f38945a4397058c8a1f08e6bcdab869fccd6e573f8099",
    "quotient-input.txt": "001eb2c114a29020f16fa3a6b604b230455ac469e23c716a90f1a15c7ca0ea1e",
    "quotient-paths.json.gz": "3437ad8345550dd905b844ef7da87f4d34adee6105fbf8599878df01359baead",
    "quotient-replay.log": "380dc923d4650e7548539f21ca122024b6fceb10b2a0526a7b6caa4f963435a1",
    "replay_boundary.py": "c92ab5079be787f4304fb7c3f9eb5460e7ba07354a4d26b00d2a499be6beb030",
    "replay_quotient.py": "65758b93cb38a747cdd6e2a83ed8690913574b1de69bcde1dcfe1e715127c3c0",
    "survey.py": "2e75a9f7329be42684527eaf6f044737ba4e59bb60bb5690b9e9756d4fb04d39"
}

def check_boundary(p):
    d,r=survey.graph(p)
    graph=survey.report(p,d,r)
    require(json.loads(gzip.decompress((HERE/'quotient-paths.json.gz').read_bytes()))==graph,
            'path and dependency inventory')
    b=json.loads((HERE/'boundary-audit.json').read_bytes())
    text=boundary.source(p,d,r)
    require((HERE/'boundary-input.txt').read_bytes()==text.encode() and
            sha(text.encode())==b['input_sha256'],'boundary source')
    boundary.review(b,d,r)
    table=dict(b['table'])
    names={n for n in table if n.startswith(boundary.NS)}
    rootNames={m for m,k,t,ax in b['roots']}
    require(len(boundary.targets(d,r))==591 and rootNames==names|set(boundary.supporting_quotients(d))
            and len(table)==len(b['table']) and len(names)==26 and not set(table)&p['old'].keys()
            and sum(table[n]=='theorem' for n in names)==20 and b['control_rejected'],
            'boundary declarations')
    require(set(table.values())=={'inductive','constructor','recursor','theorem','definition','quotient','opaque'}
            and len(table)==7825 and b['checked']==8092 and
            sum(k=='theorem' for k in table.values())==4258,'boundary kernel report')
    print('All 2,334 quotient-bearing types accounted for. The kernel verified 20 boundary theorems.')

def check():
    p=baseline()
    for name,digest in PINS.items():
        require(sha((HERE/name).read_bytes())==digest,'changed file '+name)
    a=json.loads((HERE/'quotient-audit.json').read_bytes())
    log=(HERE/'quotient-replay.log').read_text().splitlines()
    src=sources(p)
    require(a['prior']==PIN and
            a['sources']=={f:sha((HERE/f).read_bytes()) for f in (*FILES,'replay_quotient.py','archive.py')},
            'source checksums')
    text=make_source(p)
    require((HERE/'quotient-input.txt').read_bytes()==text.encode() and sha(text.encode())==a['input_sha256'],
            'combined input')
    src.pop('body')
    require(a['selection']==src and a['reproduced']=={n:p['rows'][n]['statement'].strip()
            for n in src['historical']},'historical comparison')
    require(a['newly_proved']==src['historical']==[SOLE] and len(p['targets'])==2335,
            'sole target recovered')
    terms={n:(m,k) for n,m,k in a['entries']}
    types=dict(a['types'])
    paths={p['root']:p['deps'] for p in a['paths']}
    roots={r['name']:r for r in a['rows']}
    names=set(src['names'])|set(src['replacements'])
    proven=set(src['historical'])
    require(terms.keys()==types.keys() and len(terms)==len(a['entries'])==a['declarations']==len(a['types'])==5323
            and all(v.strip() for v in types.values()),'declaration inventory')
    require(names==paths.keys()==roots.keys() and len(names)==len(a['paths'])==len(a['rows'])==6,
            'root inventory')
    require(len(proven)==1 and set(terms)&p['old'].keys()==proven,'historical use')
    require(dict(a['axes'])=={n:[] for n in names} and len(a['axes'])==6,'axioms in repaired kernel')
    for n,r in roots.items():
        m,k=terms[n]
        d=paths[n]
        kind='definition' if n in src['names'] and not src['names'][n]['theorem'] else 'theorem'
        require(k==kind==r['kind'] and r['module']==m and r['type']==types[n] and
                r['is_theorem']==(kind=='theorem') and n in d and len(set(d))==len(d) and set(d)<=terms.keys(),n)
        if n in src['replacements']:
            new=src['replacements'][n]
            require(new in d and types[n]==types[new],n+' proof')
    require(len(terms)+len(a['generated'])==a['checked']==5465 and
            len(set(a['generated']))==len(a['generated'])==142 and
            set(a['generated']).isdisjoint(terms),'recursor inventory')
    require(set(a['owners'])=={m for m,k in terms.values()} and
            set(a['owners'])<=set(a['source_imports'])|{'Recording','BottomRepair'} and
            a['excluded']==p['excluded'] and not set(a['owners'])&set(a['excluded']),'module list')
    closure=set().union(*(set(d) for d in paths.values()))
    require(len(closure)==len(a['legacy'])==521 and closure==set(a['legacy']) and
            set(a['legacyOwners'])=={terms[n][0] for n in closure} and
            all(terms[n][0].split('.')[0] in ('BottomRepair','Concise','Init','Mathlib')
                for n in closure),'direct closure')
    require(not set(terms)&{'propext','Classical.choice','Quot.sound','sorryAx'} and
            not any('LegacyCapture' in n for n in terms),'unexpected alias or axiom')
    kinds=Counter(k for m,k in terms.values())
    require(kinds.keys()<={'definition','theorem','inductive','constructor','recursor'} and
            kinds['theorem']==a['proofs']==3654 and sum(terms[n][1]=='theorem' for n in closure)==88
            and a['theorems']==6,'term kinds')
    ext={n:(m,k,types[n]) for n,(m,k) in terms.items() if m.startswith(('Drk.','Mathlib.','Batteries.'))}
    require(len(ext)==len(a['external'])==166 and set(ext)<=closure and
            ext=={n:(m,k,t) for n,m,k,t in a['external']} and
            Counter(m.split('.')[0] for m,k,t in ext.values())=={'Mathlib':166} and
            (HERE/'quotient-external.md').read_text()==external_index(a),'external terms')
    require(a['trust']==a['imports']==0 and a['control_rejected'] and 'Corrupted proof rejected' in log and
            'Checked 5465 declarations at trust level zero.' in log and
            'Checked 3 proof replacements with exact types, universe parameters and original names' in log and
            'All 6 roots have empty axiom lists after replay' in log and
            'Replayed 5323 submitted declarations with 3654 proofs and 142 additional recursors' in log,
            'kernel evidence')
    require(len(a['memberships'])==3 and all(any(l.startswith(f"Verified {a['proofs']} {tag} memberships each")
            and l in log and 'universally under WholeComparison' in l for l in a['memberships'])
            for tag in PROMISES),'membership evidence')
    print('Verified exact bottom submodule theorem and audit of',a['proofs'],'replayed proofs.')
    check_boundary(p)
    return a


if __name__=='__main__':
    check()
