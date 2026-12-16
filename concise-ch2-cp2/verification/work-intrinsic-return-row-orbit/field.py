"""Isolate the motion, limits and history proofs from the model and the earlier observation."""
from pathlib import Path
import argparse, gzip, hashlib, json, os, shutil, subprocess, tempfile, zipfile
from replay import ROOT, NS, scopes, sha, require
from layers import program, carve, quote, root_names, execute

def rows_program(expected,key='calculation'):
    roots = scopes()[key]
    src = program('pure',expected)
    out = src[:src.index('  for n in '+quote(root_names('pure')))]
    out = out.replace(NS+'trq_return',roots[0])
    out += '  for n in '+quote(roots)+' do\n'
    out += src[src.index('    unless input.contains n do throwError s!"Missing root'):src.index('  -- Each checked theorem')]
    out += src[src.index('  unless input.size =='):]
    i=out.index('namespace Concise.ContactInput')
    j=out.index('/-! Construct a new')
    if key=='calculation':
        obs=(ROOT/'prior/TransportInput.lean').read_text()
        out=out[:i]+obs[obs.index('namespace '):]+'\n'+out[j:]
        out=out.replace(', `Nat, `Bool]',']')
        inputs=[n for n in scopes()['input'] if n in {v[0] for v in expected}]
        assert inputs and all(('def '+n.split('.')[-1]+' ') in obs for n in inputs)
        out=out[:out.index('  let rowsName :=')]+out[out.index('  for n in '+quote(inputs)):]
    else:
        out=out[:i]+out[j:]
        out=out[:out.index('  let rowsName :=')]+out[out.index('  for n in '+quote(roots)):]
    return out

def package(folder,expected,checker,log,graph,key,title):
    runner=(ROOT/'squares_runner.txt').read_text().replace('the unit and return theorems','the motion, limits and history proofs')
    runner=runner[:runner.rindex('print(')]+f"print('{title} replay passed.')\n"
    roots=set(scopes()[key])
    files={
        'Check.lean':checker.encode(),
        'run.py':runner.encode(),
        'compiler.txt':(ROOT/'compiler.txt').read_bytes(),
        'expected.log':log.encode(),
        'README.md':(ROOT/(title+'.md')).read_bytes(),
        'statements.txt':''.join(n+'\n'+t+'\n\n' for n,m,k,t,d in graph['entries'] if n in roots).encode(),
        'proofs.gz':gzip.compress((folder/'proofs').read_bytes(),compresslevel=6,mtime=0),
        'edges.json.gz':gzip.compress(json.dumps(expected,separators=(',',':')).encode(),mtime=0),
        **{'source/'+m+'.lean':(ROOT/(m+'.lean')).read_bytes() for m in {m for n,m,k,t,d in graph['entries'] if n in set(graph[key]) and (ROOT/(m+'.lean')).is_file()}}
    }

    if key=='calculation':
        files['source/TransportInput.lean']=(ROOT/'prior/TransportInput.lean').read_bytes()
    return files

def save_or_check(files,save,title):
    files['SHA256SUMS']=''.join(hashlib.sha256(data).hexdigest()+'  '+name+'\n'
                               for name,data in sorted(files.items())).encode()
    target=ROOT/(title+'.zip')
    if save:
        with zipfile.ZipFile(target,'w',compression=zipfile.ZIP_DEFLATED) as z:
            for n,data in files.items():
                z.writestr(n,data)
    with zipfile.ZipFile(target) as z:
        require(z.testzip() is None and sorted(z.namelist())==sorted(files),'Incomplete row archive')
        for n,data in files.items():
            actual=z.read(n)
            if n.endswith('.gz'):
                require(gzip.decompress(actual)==gzip.decompress(data),n)
            elif n!='SHA256SUMS':
                require(actual==data,n)
        for line in z.read('SHA256SUMS').decode().splitlines():
            h,n=line.split('  ',1)
            require(hashlib.sha256(z.read(n)).hexdigest()==h,n)
    print(target.name,sha(target))

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--lean',default='lean')
    ap.add_argument('--save',action='store_true')
    args=ap.parse_args()
    env={k:v for k,v in os.environ.items() if k not in
         ('LEAN_PATH','LEAN_SRC_PATH','LEAN_SYSROOT','LEAN_PLUGIN_PATH','LEAN_PACKAGE_NAME')}
    prefix=subprocess.check_output([args.lean,'--print-prefix'],text=True,env=env,cwd=ROOT).strip()
    lean=str(Path(prefix)/'bin'/'lean')
    graph=json.load(gzip.open(ROOT/'audit.json.gz'))
    for key,title,slug in [('frame','Motion','frame'),('operators','Limits','operators'),('calculation','History','field')]:
        run_one(lean,env,graph,key,title,slug,args.save)

def run_one(lean,env,graph,key,title,slug,save):
    values=set(graph[key])
    expected=[[n,k,edges] for n,m,k,t,edges in graph['entries'] if n in values]
    require(key=='calculation' or {n.split('.')[-1] for n in values}.isdisjoint({
        'Nat','Bool','Plus','Times','ac_compact','ac_partner','ProjectiveScale','datum','squares',
        'DistinctAxis','phase','rw_indexed','rw_solution','rw_axis_codes','sgl_frame','sgl_datum','ls_marked','rg_recur','rf_solution','pure_register','Start','rf_action','rax_rule','rax_admits','rax_observe','observe','rpow_at','rgc_eval','rax_solution','au_solution'
    }),'Unexpected primitive or downstream dependence')
    checker=rows_program(expected,key)
    cutter=carve('pure').replace(quote(root_names('pure')),quote(scopes()[key]))
    with tempfile.TemporaryDirectory() as tmp, tempfile.TemporaryDirectory() as dst:
        folder=Path(tmp)
        with gzip.open(ROOT/'kernel-terms.gz') as src,(folder/'combined').open('wb') as target:
            shutil.copyfileobj(src,target)
        execute(lean,env,folder,cutter)
        work=Path(dst)
        shutil.move(str(folder/'proofs'),str(work/'proofs'))
        result=execute(lean,env,work,checker)
        require('Corrupted proof rejected' in result,'Missing negative control')
        require(json.loads((work/'entries.json').read_text())==expected,'Graph mismatch')
        for name,data in [(slug+'-kernel.txt',checker),(slug+'-kernel.log',result)]:
            if save: (ROOT/name).write_text(data)
            else: require((ROOT/name).read_text()==data,'Changed evidence '+name)
        save_or_check(package(work,expected,checker,result,graph,key,title),save,title)

if __name__=='__main__':
    main()
