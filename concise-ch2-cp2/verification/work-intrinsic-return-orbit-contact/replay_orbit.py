"""Replay the orbit contact, diagonal and two marked link relations with the recovery tower from Lean sources."""
from pathlib import Path
import argparse
import gzip
import hashlib
import json
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
NS = 'Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.'
MODS = ['Return'+s for s in 'ProbeOrbit ProbeEligible ProbeLine ProbeSeparation OrbitMatch OrbitPin OrbitCollapse LocalWeak LocalCover LocalOrigin LocalAway OrbitContact SquareCayley SquareTest SquareReturn OrbitCriteria OrbitBoth OrbitResponses OrbitReference ContactDiagonal ProbeFreeze OrbitClosure'.split()]
MODELS = 'co_missing co_examples co_real_gap co_skew_gap mt_examples mt_frozen mt_missing scp_inhabited uc_inhabited uc_missing uc_examples cf_inhabited cf_missing cf_examples cf_global cf_one_solution oc_inhabited oc_missing oc_examples'.split()
SCOPES = {
    'basis': 'oc_datum cf_datum',
    'previous_datum': 'uc_datum',
    'oldDatum': 'cf_datum',
    'datum': 'oc_datum',
    'base': 'uc_base',
    'reference': 'mt_no_cover',
    'stationary': 'mt_not_still',
    'origin': 'mt_origin mt_intersection',
    'gain': 'mt_gain mt_growth_iff',
    'reduced': 'mt_equivalent mt_exact',
    'solution': 'mt_solution mt_equation',
    'tower': 'mt_tower',
    'record': 'mt_record',
    'freeze': 'mt_freeze',
    'effects': 'scp_change scp_roles',
    'history': 'scp_history',
    'same_motion': 'scp_tower',
    'records': 'scp_some scp_every scp_discharge',
    'minimal': 'uc_plane uc_roots',
    'localContact': 'uc_local',
    'column': 'uc_same_actions',
    'mixed': 'uc_mixed',
    'commute': 'uc_commute',
    'scalar': 'uc_scalar',
    'restored': 'uc_trials uc_equivalent uc_pairs',
    'test': 'uc_marked uc_exact',
    'new_solution': 'uc_solution uc_equation',
    'actions': 'uc_bridges uc_exact_action uc_line_fixed uc_detect',
    'new_tower': 'uc_tower',
    'new_record': 'uc_record uc_membership',
    'marks': 'cf_marks',
    'localTurns': 'cf_turns cf_origin',
    'weak': 'cf_unmarked',
    'addition': 'cf_addition cf_opposite',
    'change': 'cf_loop_base',
    'cycle': 'cf_period cf_twice',
    'square': 'cf_square cf_commute',
    'choice': 'cf_cases',
    'markTest': 'cf_marked',
    'frameTest': 'cf_marked cf_exact',
    'motion': 'cf_dynamics cf_orientation',
    'normal': 'cf_normalize',
    'criterion': 'cf_equation cf_solution',
    'atMark': 'cf_fixed',
    'oldEntry': 'cf_tower',
    'receipt': 'cf_membership cf_record',
    'pairRule': 'cf_register',
    'radialMatch': 'oc_preimage oc_target oc_trials oc_pin',
    'collapse': 'oc_of_trials',
    'awayCase': 'aw_direct',
    'sourceStep': 'oc_source',
    'markedStep': 'oc_marked',
    'allHits': 'oc_share oc_rigid',
    'doubleTest': 'sq_test',
    'crossed': 'sq_return',
    'criterionNew': 'oc_exact',
    'joint': 'oc_equation oc_solution',
    'labelTest': 'oc_select oc_names',
    'bothFrames': 'oc_both oc_again',
    'diagonal': 'oc_point',
    'entry': 'oc_tower',
    'folds': 'oc_membership oc_record',
    'negative': 'oc_freeze pc_duplicate',
}
PINS = {
    'prior/imports.txt': 'faaadf2e956752e8e01851a50b13a6c479ad1cde3daed7e592fca907f4969086',
    'prior/frame-input.txt': '0e028bdb495d489dfeb4f759b9cb360845bfd99d89a09f758a86e0b70347b254',
    'prior/coherence-history.json': '433f8caf16841e4ed6e759955a36368d878804f4468d339916f25e7510abdcf3',
    'forbidden.txt': '48feff653cf899ee88f57e4e95bd6133026f4b8f981ad415f8875f0ef20a643e',
}

def require(ok, detail):
    if not ok:
        raise SystemExit(detail)

def sha(x):
    return hashlib.sha256(x).hexdigest()

def names(xs):
    return ', '.join(chr(96)+x for x in xs)


def check_paths():
    """A local file must never shadow a transitive predecessor."""
    import_paths = list(dict.fromkeys((ROOT/'lean_path.txt').read_text().strip().split(':')))
    for path in import_paths:
        root=Path(path)
        require(root.is_dir(),'Missing Lean path '+path)
        for m in MODS:
            require(not (root/(m+'.olean')).exists(),'Module name conflict '+m+' with '+path)
    require(not set(MODS).intersection((ROOT/'prior/imports.txt').read_text().splitlines()),'Name conflict with prior module')

def assemble():
    for f,h in PINS.items():
        require(sha((ROOT/f).read_bytes())==h, 'Pinned input changed '+f)
    raw = (ROOT/'prior/frame-input.txt').read_text()
    start = raw.index('/-! Construct a new')
    src, audit = raw[:start], raw[start:]
    seen = {'ReturnFrameMarks','ReturnFrameRegister','ReturnFrameChoice','ReturnFramePeriod'}
    require(not set(MODS).intersection((ROOT/'prior/imports.txt').read_text().splitlines()),'Predecessor name conflict')
    require(set(p.stem for p in ROOT.glob('Return*.lean')) == set(MODS),'Module inventory')
    owners = []
    roots = {}
    for m in MODS:
        f = ROOT
        s = (f/(m+'.lean')).read_text()
        imports = re.findall(r'^import (\w+)$',s,re.M)
        require(bool(imports) and set(imports)<=seen and len(imports)==s.count('import '),m+' imports')
        seen.add(m)
        src += re.sub(r'^import .*\n','',s,flags=re.M)+'\n'
        decls = re.findall(r'^(theorem|def) (\w+)',s,re.M)
        require([n for k,n in decls]==re.findall(r'^#print axioms (\w+)$',s,re.M),m+' axiom reports')
        for kind,n in decls:
            require(n not in roots and n.startswith(('pc_','lc_','aw_','sq_','oc_')),n)
            roots[n] = [m,'theorem' if kind=='theorem' else 'definition']
        lst = names(NS+n for _,n in decls)
        owners.append('    if ['+lst+'].any (fun p => p.isPrefixOf n) then some '+chr(96)+m+' else')
    mark = '    none\n  return env.header.moduleNames[i]!'
    require(audit.count(mark)==1,'Source classification')
    audit = audit.replace(mark,'\n'.join(owners)+'\n'+mark)
    for var,extra in [('names',names(NS+n for n in roots)),('mods',names(MODS))]:
        header = '  let '+var+' : Array Name := #['
        k = audit.index(']\n',audit.index(header))
        audit = audit[:k]+', '+extra+audit[k:]
    kth = sum(k=='theorem' for _,k in roots.values())
    audit = audit.replace('proofs.size == 355 && types.size == 374',
        f'proofs.size == {355+kth} && types.size == {374+len(roots)}')
    a = audit.index('  let abstractRoots')
    b = audit.index('  let (direct, _)',a)
    audit = audit[:a]+'  let abstractRoots := types.keys.filter fun n => !['+names(NS+n for n in MODELS)+'].contains n\n'+audit[b:]
    a = audit.index('  let (basis, _) ← collectChecked')
    b = audit.index('  let mut bodies',a)
    group = ''
    fields = ''
    for name,lst in SCOPES.items():
        group += '  let ('+name+', _) ← collectChecked env ['+names(NS+n for n in lst.split())+'] blocked true\n'
        fields += '("'+name+'", named '+name+'.keys), '
    audit = audit[:a]+group+audit[b:]
    a = audit.index('("basis", named basis.keys)')
    b = audit.index('("bodies", Json.arr bodies)',a)
    audit = audit[:a]+fields+audit[b:]
    audit = audit.replace('Joint.cf_tower\n','Joint.oc_tower\n')
    audit = audit.replace('FRAME_REPORT ', 'ORBIT_REPORT ')
    return src+audit,roots

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--save',action='store_true')
    args=p.parse_args()
    check_paths()
    src,roots=assemble()
    with tempfile.TemporaryDirectory() as temp:
        for f in ['lean.sh','lean_path.txt','forbidden.txt']:
            shutil.copyfile(ROOT/f,Path(temp)/f)
        cmd=['sh','lean.sh','-s','131072','--stdin']
        run=subprocess.run(cmd,cwd=temp,text=True,input=src,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    lines=run.stdout.splitlines()
    doc=[l.removeprefix('ORBIT_REPORT ') for l in lines if l.startswith('ORBIT_REPORT ')]
    pairs=[l.removeprefix('PAIR_NAMES ') for l in lines if l.startswith('PAIR_NAMES ')]
    log=['Combined input '+sha(src.encode())]+[l for l in lines if not l.startswith(('ORBIT_REPORT ','PAIR_NAMES '))]
    print('\n'.join(l for l in log if 'does not depend on any axioms' not in l)[:3500])
    require(run.returncode==0 and len(doc)==1,'Kernel replay failed')
    data=json.loads(doc[0])
    require(len(pairs)==1,'Missing paired name inventory')
    pairNames=json.loads(pairs[0])
    require(len(pairNames)==data['proofs'] and set(pairNames)=={n for n,m,k,s,d in data['entries'] if k=='theorem'},
            'Paired inventory differs from proof names')
    data['paired_membership']=pairNames
    data.update(input_sha256=sha(src.encode()),columns=['name','owner','kind','signature','dependencies'],
        lean=subprocess.check_output(['sh','lean.sh','--version'],cwd=ROOT,text=True).strip(),
        new_modules=MODS)
    require({r['name'].removeprefix(NS):[r['module'],r['kind']] for r in data['rows']
             if r['module'] in MODS}==roots,'New roots')
    require(all(not r['axioms'] for r in data['rows']),'Axioms')
    require(all(len(e)==5 for e in data['entries']),'Dependency rows')
    require('Corrupted proof rejected' in log,'Missing control')
    for f,body in {'orbit-input.txt':src,'orbit-replay.log':'\n'.join(log)+'\n',
            'orbit-audit.json.gz':json.dumps(data,ensure_ascii=False,sort_keys=True)+'\n'}.items():
        path=ROOT/f
        if args.save:
            if f.endswith('.gz'):
                path.write_bytes(gzip.compress(body.encode(),mtime=0))
            else:
                path.write_text(body)
        else:
            saved=gzip.open(path,'rt').read() if f.endswith('.gz') else path.read_text()
            require(body==saved,'Replay differs for '+f)
    print('Kernel checks passed.')

if __name__=='__main__':
    main()
