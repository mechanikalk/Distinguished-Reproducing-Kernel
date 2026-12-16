from pathlib import Path as L
base=L('diagnostics/objects')
base.mkdir(exist_ok=True)
for src in L('lean_path.txt').read_text().strip().split(':')[:-2]:
    for p in L(src).glob('*.olean*'):
        dest=base/p.name
        if not dest.exists() and p.is_file():dest.symlink_to(p)
print(len(list(base.iterdir())))
