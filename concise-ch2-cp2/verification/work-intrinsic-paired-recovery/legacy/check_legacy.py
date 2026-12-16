"""Offline integrity and coverage check. Use replay_legacy.py for kernel validation."""
from collections import Counter
from replay_legacy import make_source, external_index, roots_for_replay
from scan import H,R,sha,require,SCOPE,JOINT,json

def read(name):
    return json.loads((H/name).read_bytes())

def check():
    a=read('legacy-audit.json')
    h=read('legacy-history.json')
    source=(H/'legacy-input.txt').read_bytes()
    log=(H/'legacy-replay.log').read_text().splitlines()
    for path,digest in PINS.items():
        require(sha((H/path).read_bytes())==digest,'changed evidence '+path)
    for path,digest in a['sources'].items():
        require(sha((H/path).read_bytes())==digest,'changed script '+path)
    require(h['scope_sha256']==SCOPE and h['joint_sha256']==JOINT and read('legacy-pins.json')==h['pins'],
            'historical pins')
    require(sha(json.dumps(h['original'],sort_keys=True,ensure_ascii=False).encode())==SCOPE,
            'earlier names or statements')
    require(sha((H/'legacy-history.json').read_bytes())==a['history_sha256'],'history digest')
    require(sha(source)==a['input_sha256'] and source.startswith(b'import Concise\nimport TurnAdjoint\nimport GrowthModel\nimport Lean\n'),
            'input or imports')
    if (R/'energy'/'energy-input.txt').is_file():
        require(make_source(h['original']).encode()==source,'input reconstruction')
    if (R/'candidates.json').is_file() and (R/'JointAdjoints.zip').is_file():
        require(roots_for_replay()==h['original'],'historical source')
    roots={r['name']:r for r in a['rows']}
    require(len(a['rows'])==len(roots)==a['theorems']==320 and
            roots.keys()==h['original'].keys()==h['reproduced'].keys(),'historical coverage')
    terms={n:(m,k) for n,m,k in a['entries']}
    require(len(terms)==len(a['entries'])==a['declarations'] and
            a['terms']==[n for n,m,k in a['entries']],'total inventory')
    for n,r in roots.items():
        prior=h['original'][n]
        require(n in a['legacy'] and terms[n]==(r['module'],'theorem') and r['kind']=='theorem'
                and r['is_theorem'] and not r['axioms'] and not prior['axioms'] and prior['report']==0
                and prior['statement'].strip()==h['reproduced'][n] and ('@'+n).encode() in source,n)
    require(len(terms)+len(a['generated'])==a['checked']==7115 and
            not set(a['generated'])&terms.keys() and len(a['generated'])==len(set(a['generated'])),'recursors')
    require(set(a['owners'])=={m for m,k in terms.values()} and
            set(a['owners'])<=set(a['source_imports'])|{'Recording'} and
            not set(a['owners'])&set(a['excluded']),'owner list')
    require(len(a['legacy'])==len(set(a['legacy']))==2293 and set(a['legacy'])<=terms.keys()
            and set(a['legacyOwners'])=={terms[n][0] for n in a['legacy']},'legacy closure')
    require(not set(terms)&{'propext','Classical.choice','Quot.sound','sorryAx'} and
            not any('LegacyCapture' in n for n in terms),'unexpected axiom or alias')
    kinds=Counter(k for m,k in terms.values())
    require(kinds.keys()<={'definition','theorem','inductive','constructor','recursor','opaque'} and
            a['proofs']==kinds['theorem']==4311 and
            sum(terms[n][1]=='theorem' for n in a['legacy'])==814,'term kinds')
    ext={n:(m,k) for n,m,k in a['entries'] if m.startswith(('Drk.','Mathlib.'))}
    require(len(ext)==len(a['external'])==256 and set(ext)<=set(a['legacy']) and
            ext=={n:(m,k) for n,m,k,t in a['external']} and
            all(t.strip() for n,m,k,t in a['external']),'external terms')
    require((H/'legacy-external.md').read_text()==external_index(a),'external index')
    require(not a['imports'] and not a['trust'] and a['control_rejected'] and
            'Corrupted proof rejected' in log and
            f"Checked {a['checked']} declarations at trust level zero." in log and
            f"Replayed {len(terms)} submitted declarations with {a['proofs']} proofs and {len(a['generated'])} additional recursors" in log,
            'trust, kernel or negative control')
    require(len(a['memberships'])==3 and all(any(l.startswith(f"Verified {a['proofs']} {tag} memberships each")
            and l in log and 'universally under WholeComparison' in l for l in a['memberships'])
            for tag in ['verified-bit','first-step and all radial fixed-state','finite-depth']),'membership')
    print('Verified archived evidence for 320 historical roots, 814 proofs in their dependency set,',
          '4,311 proofs with recording support, 256 external declarations.')
    return a

PINS = {
  "legacy-audit.json": "bb012bb453600b811ed67f5df414408d74e8fd2ff752c6d1f6a7d5d0371ca4d2",
  "legacy-external.md": "0b97396e6ce1ed9758d85eb7d58b2bc25d0455094a19d4d3ff614efdd3eb39af",
  "legacy-history.json": "cd3d7a5a3406666b771ca44038b9af145d44b6376169be02da3ed3bb46694e64",
  "legacy-input.txt": "51ab17a0a2f7032b0d15e2bfebad7504b2b3f701425d8ca998e482f20daeee86",
  "legacy-pins.json": "769ac0ad063c81ca02cc65cbefc8718582d9561dc344a21ec38b72ec011347ff",
  "legacy-replay.log": "f6a52d2e8e4d76441ebfdcb094b5e5572a31a02d432a8321e2d12e03980edcfe"
}

if __name__=='__main__':
    check()
