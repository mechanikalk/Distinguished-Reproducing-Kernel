#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset LEAN_SRC_PATH
export LEAN_NUM_THREADS=1
export LEAN_SYSROOT=/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct
exec python3 -B -c '
from pathlib import Path
import tempfile,subprocess,os,sys
search=Path("lean_path.txt").read_text().strip().split(":")
with tempfile.TemporaryDirectory() as tmp:
    first={}
    for root in dict.fromkeys(search):
        if root in search[-2:]: continue
        for prefix in ("fold","thermal"):
            dest=Path(tmp)/prefix
            if not dest.exists() and (Path(root)/prefix).is_dir(): dest.symlink_to(Path(root)/prefix)
        for src in Path(root).glob("*.olean"):
            first.setdefault(src.name,src)
    for name,src in first.items():
        (Path(tmp)/name).symlink_to(src)
        ir=src.with_suffix(".ir")
        if ir.is_file(): (Path(tmp)/ir.name).symlink_to(ir)
    os.environ["LEAN_PATH"]=":".join([os.getcwd(),tmp]+search[-2:])
    sys.exit(subprocess.call([os.environ["LEAN_SYSROOT"]+"/bin/lean","-DwarningAsError=true","-R",os.getcwd(),*sys.argv[1:]]))
' "$@"
