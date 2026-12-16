"""Check the saved energy evidence without invoking Lean. Run replay_energy.py for a fresh proof check."""
from pathlib import Path
from collections import Counter
import json,zipfile
from replay_energy import HERE,ROOT,SIGNED,JOINT,SCOPE,PINS,SPECIAL,require,sha,code

# Immutable saved results for the standalone check. The live replay recomputes all files.
EVIDENCE = {'energy-audit.json': '78a264951dfb59756c1e3bcda9a2d46565373de7dfbd9a9311174ca3a8269044', 'energy-history.json': 'c56d613d18e4ca026fb64d52e35a59ec3281e4e476e196fc018309cb99120d60', 'energy-input.txt': '1165fc14010f4c27312a12884c6c198ec36e3ff463112cc1e126e39d78506ab5', 'energy-replay.log': '0a76e3637c34969d7a8fee52af9a9be0c49eac7d6b3853665ae373b7fe167a3e'}

def check():
    for name,digest in EVIDENCE.items():
        require(sha((HERE/name).read_bytes())==digest,'changed evidence '+name)
    audit=json.loads((HERE/'energy-audit.json').read_bytes())
    history=json.loads((HERE/'energy-history.json').read_bytes())
    source=(HERE/'energy-input.txt').read_bytes()
    lines=(HERE/'energy-replay.log').read_text().splitlines()
    require(audit['baseline_sha256']==SIGNED and audit['joint_sha256']==JOINT and audit['pins']==PINS,
            'baseline pins')
    require(sha(source)==audit['input_sha256'] and sha((HERE/'replay_energy.py').read_bytes())==audit['script_sha256'],
            'script or source changed')
    require(source.startswith(b'import EnergyModel\nimport TurnAdjoint\nimport GrowthModel\nimport Lean\n'),
            'wrong imports')
    require(sha(json.dumps(history['selected'],sort_keys=True,ensure_ascii=False).encode())==SCOPE,
            'selection')
    if (ROOT/'candidates.json').is_file():
        c=json.loads((ROOT/'candidates.json').read_bytes())
        require(history['selected']=={n:r for n,r in c['residual'].items()
                    if r['report']==33 or r['reason']=='excluded_owner'},'residuals')
    if (ROOT/'JointAdjoints.zip').is_file():
        archive=ROOT/'JointAdjoints.zip'
        require(sha(archive.read_bytes())==JOINT,'prior archive')
        with zipfile.ZipFile(archive) as z:
            basis=json.loads(z.read('work-intrinsic-joint-adjoints/joint-basis.json'))
        require(history['reports']==[basis['reports'][i] for i in [2,33]],'earlier reports')
        for n,r in history['expected'].items():
            b=basis['entries'][n]
            require(not b['axioms'] and b['statement']==r['statement'] and b['report']==r['report'],n)
    if (ROOT/'SignedDiagonal.zip').is_file():
        require(source==code(history).encode(),'source reconstruction')
    require(audit['imports']==audit['trust']==0 and audit['control_rejected'],'kernel')
    require(not any(m.startswith(('Drk','Mathlib')) or (m.startswith('Energy') and m not in SPECIAL)
                    for m in audit['source_imports']),'unexpected import')
    terms={n:(m,k) for n,m,k in audit['entries']}
    require(len(terms)==len(audit['entries'])==audit['declarations'] and sorted(terms)==sorted(audit['terms']),
            'term coverage')
    require(len(terms)+len(audit['generated'])==audit['checked'] and
            len(set(audit['generated']))==len(audit['generated']) and not terms.keys() & set(audit['generated']),
            'recursors')
    require(set(terms).isdisjoint({'Classical.choice','propext','Quot.sound','sorryAx'}) and
            not any(n.startswith(('Mathlib','Drk')) for n in terms),'forbidden names')
    require(set(audit['owners'])=={m for m,k in terms.values()} and
            not set(audit['owners']).intersection(audit['excluded']) and
            set(SPECIAL)<=set(audit['owners']) and
            set(audit['owners'])<=set(audit['source_imports'])|{'Recording'},'owners')
    kinds=Counter(k for m,k in terms.values())
    require(kinds.keys()<={'theorem','definition','inductive','constructor','recursor','opaque'}
            and kinds['theorem']==audit['proofs'],'kinds')
    roots={r['name']:r for r in audit['rows']}
    require(len(roots)==len(audit['rows'])==audit['theorems']==36 and
            roots.keys()==history['expected'].keys()==history['selected'].keys(),'root coverage')
    for n,r in roots.items():
        sel=history['selected'][n]
        orig=history['expected'][n]
        require(terms[n]==(orig['module'],'theorem') and r['module']==orig['module'] and
                r['type'].strip()==orig['statement'].strip()==sel['statement'].strip() and
                r['kind']=='theorem' and r['is_theorem'] and not r['axioms'] and not sel['axioms'] and
                sel['report']==orig['report'] and ('`'+n).encode() in source,n)
    require(Counter(r['report'] for r in history['expected'].values())=={2:14,33:22},'report split')
    count=audit['proofs']
    require(lines[0]=='Separate energy input '+audit['input_sha256'] and
            'Corrupted proof rejected' in lines and
            f"Checked {audit['checked']} declarations at trust level zero." in lines and
            f"Replayed {len(terms)} submitted declarations with {count} proofs and {len(audit['generated'])} additional recursors" in lines,
            'log')
    require(len(audit['memberships'])==3 and all(any(l.startswith(f'Verified {count} {label} memberships each')
                and l in lines and 'universally under WholeComparison' in l for l in audit['memberships'])
                for label in ('verified-bit','first-step and all radial fixed-state','finite-depth')),'recording')
    print('Verified archived energy evidence for 36 distinct theorem roots,',count,'proofs including dependencies.')
    return audit

if __name__=='__main__':
    check()
