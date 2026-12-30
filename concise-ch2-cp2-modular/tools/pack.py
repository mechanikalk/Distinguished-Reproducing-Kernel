"""Build the compact support files from the immutable predecessor archive."""
import gzip
import hashlib
import os
from pathlib import Path
import shutil
import tempfile

from plan import ROOT, OLD, plan, need, sha
import lean_guard as guard


def pack():
    lean=Path(os.environ.get('MODULAR_LEAN','/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean'))
    need(sha(lean.read_bytes())=='b48bc5ab229bd8b320a224b87e20fc428dba6fa8a1c054bd4fa6def846e19997','toolchain')
    old=OLD/'kernel-terms.gz'
    with old.open('rb') as f:
        need(hashlib.file_digest(f,'sha256').hexdigest()=='cd9dec1191375aaf6b0b98576b34bddfdd87a208b2439773f67c3908aaa4bb34','proof data')
    *_,inputs=plan()
    names=sorted(set.union(*inputs.values()))
    need(len(names)==5901, 'supplier inventory')
    manifest=''.join(k+'\t'+n+'\n' for k,ns in inputs.items() for n in sorted(ns))
    support=ROOT/'support'
    support.mkdir(exist_ok=True)
    saved=Path.cwd()
    with tempfile.TemporaryDirectory(prefix='compact-predecessor-') as t:
        tmp=Path(t)
        (tmp/'wanted').write_text('\n'.join(names))
        shutil.copyfile(ROOT/'tools/Carve.lean',tmp/'Carve.lean')
        with gzip.open(old,'rb') as f, (tmp/'original').open('wb') as out:
            shutil.copyfileobj(f,out)
        try:
            os.chdir(tmp)
            guard.LEAN_MB=guard.RSS_MB=10_000_000_000//1024**2
            rc=guard.main(str(lean),['-DElab.async=false','-DwarningAsError=true','-DmaxHeartbeats=0','Carve.lean'])
            need(rc==0, 'carving failed')
        finally:
            os.chdir(saved)
        blobs={'terms.gz':gzip.compress((tmp/'reduced').read_bytes(),compresslevel=6,mtime=0),
               'inputs.tsv':manifest.encode()}
        for name,b in blobs.items():
            out=support/name
            if out.exists():
                need(out.read_bytes()==b, 'reproduction differed for '+name)
            else:
                out.write_bytes(b)
            print(name,len(b),sha(b))


if __name__=='__main__':
    pack()
