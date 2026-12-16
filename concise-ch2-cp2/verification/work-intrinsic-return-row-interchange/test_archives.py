"""Run the smaller packages exactly as distributed, isolated from the project."""
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, sys, zipfile

root=Path(__file__).resolve().parent
for name in ('Frame.zip','Operators.zip','Interchange.zip','Recovery.zip'):
    print(name,flush=True)
    with zipfile.ZipFile(root/name) as z, TemporaryDirectory() as tmp:
        if z.testzip() is not None:
            raise ValueError(name)
        z.extractall(tmp)
        subprocess.run([sys.executable,'-B','run.py',sys.argv[1] if len(sys.argv)>1 else 'lean'],
                       cwd=tmp,check=True)
