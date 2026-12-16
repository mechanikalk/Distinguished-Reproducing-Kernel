"""Replay the reduction and the preceding return tower from Lean sources."""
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
MODS = ['ReturnMeet'+x for x in 'Base Positive Move MoveFew Quiet Transport Exception StillFrame StillDir StillAnswers StillCycle StillExchange StillSupply Mate Colours Compose Independent Route Odd Nine Stationary Origin Probe Clean Growth Datum Tower Freeze Examples'.split()]
MODELS = 'co_missing co_examples co_real_gap co_skew_gap mt_examples mt_frozen mt_missing'.split()
SCOPES = {
    'basis': 'mt_st_dir mt_st_rot mt_datum mt_process',
    'datum': 'mt_datum',
    'reference': 'mt_no_cover',
    'stationary': 'mt_not_still',
    'origin': 'mt_origin mt_intersection',
    'gain': 'mt_gain mt_growth_iff',
    'reduced': 'mt_equivalent mt_exact',
    'solution': 'mt_solution mt_equation',
    'tower': 'mt_tower',
    'record': 'mt_record',
    'freeze': 'mt_freeze',
}
PINS = {
    'prior/coherence-input.txt': '75d8455ceb3577973cddba3176d571808983a47722e003b1e863dcae6d00d01a',
    'prior/ReturnCoTower.lean': '84b44ceb1fe478269d55e71dd111d50d6823157c7b3b3e0611f6a74f99b2c996',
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

def assemble():
    for f,h in PINS.items():
        require(sha((ROOT/f).read_bytes())==h, 'Pinned input changed '+f)
    raw = (ROOT/'prior/coherence-input.txt').read_text()
    start = raw.index('/-! Construct a new')
    src, audit = raw[:start], raw[start:]
    seen = {'ReturnCoThermal','ReturnCoExamples'}
    require(set(p.stem for p in ROOT.glob('ReturnMeet*.lean')) == set(MODS),'Module inventory')
    owners = []
    roots = {}
    for m in ['ReturnCoTower']+MODS:
        f = ROOT/'prior' if m=='ReturnCoTower' else ROOT
        s = (f/(m+'.lean')).read_text()
        imports = re.findall(r'^import (\w+)$',s,re.M)
        require(bool(imports) and set(imports)<=seen and len(imports)==s.count('import '),m+' imports')
        seen.add(m)
        src += re.sub(r'^import .*\n','',s,flags=re.M)+'\n'
        decls = re.findall(r'^(theorem|def) (\w+)',s,re.M)
        require([n for k,n in decls]==re.findall(r'^#print axioms (\w+)$',s,re.M),m+' axiom reports')
        for kind,n in decls:
            require(n not in roots and n.startswith('co_' if m=='ReturnCoTower' else 'mt_'),n)
            roots[n] = [m,'theorem' if kind=='theorem' else 'definition']
        lst = names(NS+n for _,n in decls)
        owners.append('    if ['+lst+'].any (fun p => p.isPrefixOf n) then some '+chr(96)+m+' else')
    mark = '    none\n  return env.header.moduleNames[i]!'
    require(audit.count(mark)==1,'Source classification')
    audit = audit.replace(mark,'\n'.join(owners)+'\n'+mark)
    for var,extra in [('names',names(NS+n for n in roots)),('mods',names(['ReturnCoTower']+MODS))]:
        header = '  let '+var+' : Array Name := #['
        k = audit.index(']\n',audit.index(header))
        audit = audit[:k]+', '+extra+audit[k:]
    kth = sum(k=='theorem' for _,k in roots.values())
    audit = audit.replace('proofs.size == 91 && types.size == 100',
        f'proofs.size == {91+kth} && types.size == {100+len(roots)}')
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
    audit = audit.replace('Joint.co_trace\n','Joint.mt_tower\n')
    audit = audit.replace('toJson #[n.toString, m.toString, kindOf c, sig]',
        'Json.arr #[toJson n.toString, toJson m.toString, toJson (kindOf c), toJson sig, named c.getUsedConstantsAsSet.toList]')
    audit = audit.replace('COHERENCE_REPORT ', 'MEET_REPORT ')
    return src+audit,roots

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--save',action='store_true')
    args=p.parse_args()
    src,roots=assemble()
    with tempfile.TemporaryDirectory() as temp:
        for f in ['lean.sh','lean_path.txt','forbidden.txt']:
            shutil.copyfile(ROOT/f,Path(temp)/f)
        cmd=['sh','lean.sh','-s','131072','--stdin']
        run=subprocess.run(cmd,cwd=temp,text=True,input=src,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    lines=run.stdout.splitlines()
    doc=[l.removeprefix('MEET_REPORT ') for l in lines if l.startswith('MEET_REPORT ')]
    log=['Combined input '+sha(src.encode())]+[l for l in lines if not l.startswith('MEET_REPORT ')]
    print('\n'.join(l for l in log if 'does not depend on any axioms' not in l)[:3500])
    require(run.returncode==0 and len(doc)==1,'Kernel replay failed')
    data=json.loads(doc[0])
    data.update(input_sha256=sha(src.encode()),columns=['name','owner','kind','signature','dependencies'],
        lean=subprocess.check_output(['sh','lean.sh','--version'],cwd=ROOT,text=True).strip(),
        new_modules=MODS)
    require({r['name'].removeprefix(NS):[r['module'],r['kind']] for r in data['rows']
             if r['module'] in MODS+['ReturnCoTower']}==roots,'New roots')
    require(all(not r['axioms'] for r in data['rows']),'Axioms')
    require(all(len(e)==5 for e in data['entries']),'Dependency rows')
    require('Corrupted proof rejected' in log,'Missing control')
    for f,body in {'meet-input.txt':src,'meet-replay.log':'\n'.join(log)+'\n',
            'meet-audit.json.gz':json.dumps(data,ensure_ascii=False,sort_keys=True)+'\n'}.items():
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
