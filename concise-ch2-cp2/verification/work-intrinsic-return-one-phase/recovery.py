"""Isolate only five user-facing results. The earlier measurement results
take ContactInput.datum, which op_fold recovers from ContactInput.phase."""
from pathlib import Path
import argparse, gzip, hashlib, json, os, shutil, subprocess, tempfile, zipfile
from replay import ROOT, NS, require, declarations, sha
from layers import program, carve, quote, root_names, execute

names=['op_recovery','op_fold','op_solution','mg_from_input','UnitExterior.exterior_from_return']
roots=[NS+n for n in names]

def material():
    data=json.load(gzip.open(ROOT/'audit.json.gz'))
    rows={e[0]:e for e in data['entries']}
    direct=set(data['pure'])
    def closure(ns):
        seen=set()
        todo=list(ns)
        while todo:
            n=todo.pop()
            if n in seen: continue
            seen.add(n)
            todo.extend(rows[n][4])
        return seen
    group=closure(roots)
    require(group<=direct,'Outside the model-free fragment')
    require({'Concise.ContactInput.'+n for n in ('phase','squares','datum')}<=group,'Missing statement')
    require(not any(rows[n][1] in ('ReturnOneModels','ReturnBareModels','HistoricalEqualityBoundary',
             'ReturnPointFailure','ReturnPointObstruction','ReturnPointCopies','ReturnPointTests') for n in group),
             'Recovery uses examples or historical boundary')
    require({NS+n for n in ('op_prior','op_equivalent','pure_register','op_prepare','op_replace','op_read')}<=group,
            'Missing equivalence or registration')
    members=set(data['members'])
    stats=['root\tdeclarations\ttheorems']
    statements=''
    for n in roots:
        subset=closure([n])
        stats.append(n+'\t'+str(len(subset))+'\t'+str(len(subset & members)))
        statements+=n+'\n'+rows[n][3]+'\n\n'
    stats.append('union\t'+str(len(group))+'\t'+str(len(group&members)))
    expected=[[n,k,edges] for n,m,k,t,edges in data['entries'] if n in group]
    def narrow(text):
        old=quote(root_names('pure'))
        require(text.count(old)==1,'Root marker changed')
        return text.replace(old,quote(roots))
    checker=narrow(program('pure',expected))
    cutter=narrow(carve('pure'))
    return expected,checker,cutter,statements,'\n'.join(stats)+'\n'

def files_for(expected,checker,statements,stats,result):
    files={'Check.lean':checker.encode(),'expected.log':result.encode(),
            'compiler.txt':(ROOT/'compiler.txt').read_bytes(),
            'run.py':(ROOT/'squares_runner.txt').read_bytes(),
            'README.md':(ROOT/'Recovery.md').read_bytes(),
            'statements.txt':statements.encode(),'roots.tsv':stats.encode(),
            'source/ReturnBareInput.lean':(ROOT/'prior/ReturnBareInput.lean').read_bytes(),
            'source/ReturnSingleInput.lean':(ROOT/'prior/ReturnSingleInput.lean').read_bytes()}
    included={n for n,k,d in expected}
    for n,(m,k) in declarations().items():
        if n in included:
            files['source/'+m+'.lean']=(ROOT/(m+'.lean')).read_bytes()
    return files

def offline():
    expected,checker,_,statements,stats=material()
    require((ROOT/'recovery-roots.tsv').read_text()==stats,'Root table')
    result=(ROOT/'recovery-kernel.log').read_text()
    require('Corrupted proof rejected' in result and
        'Replayed '+str(len(expected))+' declarations, '+str(sum(k=='theorem' for n,k,e in expected))+' theorems,' in result,
        'Incomplete checks')
    with zipfile.ZipFile(ROOT/'Recovery.zip') as z:
        for line in z.read('SHA256SUMS').decode().splitlines():
            digest,name=line.split('  ',1)
            require(hashlib.sha256(z.read(name)).hexdigest()==digest,name)
        for name,content in files_for(expected,checker,statements,stats,result).items():
            require(z.read(name)==content,name)
        require(json.loads(gzip.decompress(z.read('edges.json.gz')))==expected,'Recovery edges')

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--lean',default='lean')
    ap.add_argument('--save',action='store_true')
    args=ap.parse_args()
    env={k:v for k,v in os.environ.items() if k not in
         ('LEAN_PATH','LEAN_SRC_PATH','LEAN_SYSROOT','LEAN_PLUGIN_PATH','LEAN_PACKAGE_NAME')}
    prefix=subprocess.check_output([args.lean,'--print-prefix'],text=True,env=env).strip()
    lean=str(Path(prefix)/'bin'/'lean')
    expected,checker,cutter,statements,stats=material()
    with tempfile.TemporaryDirectory() as tmp, tempfile.TemporaryDirectory() as dst:
        folder=Path(tmp)
        with gzip.open(ROOT/'kernel-terms.gz') as src,(folder/'combined').open('wb') as target:
            shutil.copyfileobj(src,target)
        execute(lean,env,folder,cutter)
        work=Path(dst)
        shutil.move(str(folder/'proofs'),str(work/'proofs'))
        result=execute(lean,env,work,checker)
        require(json.loads((work/'entries.json').read_text())==expected,'Graph mismatch')
        if args.save:
            (ROOT/'recovery-roots.tsv').write_text(stats)
            (ROOT/'recovery-kernel.log').write_text(result)
            files=files_for(expected,checker,statements,stats,result)
            files['proofs.gz']=gzip.compress((work/'proofs').read_bytes(),compresslevel=6,mtime=0)
            files['edges.json.gz']=gzip.compress(json.dumps(expected,separators=(',',':')).encode(),mtime=0)
            files['SHA256SUMS']=''.join(hashlib.sha256(data).hexdigest()+'  '+name+'\n'
                for name,data in sorted(files.items())).encode()
            with zipfile.ZipFile(ROOT/'Recovery.zip','w',compression=zipfile.ZIP_DEFLATED) as z:
                for n,data in files.items(): z.writestr(n,data)
        else:
            require((ROOT/'recovery-kernel.log').read_text()==result,'Replay changed')
    offline()
    print('Recovery.zip',sha(ROOT/'Recovery.zip'))

if __name__=='__main__':
    main()
