from pathlib import Path
import re,sys
f=Path(sys.argv[1]+'.lean')
h=f.read_text()
ns=re.search('namespace (.*)',h).group(1)
roots=['`'+ns+'.'+x for m in sorted(Path('.').glob('ReturnBareTurn*.lean')) for x in re.findall(r'#print axioms (\w+)',m.read_text())]
a=Path('../work-intrinsic-return-basisfree-lab/diagnostics/Deps.lean').read_text().replace('ReturnPureBasis',f.stem).replace('`'+ns+'.pure_change',',\n    '.join(roots))
Path('diagnostics/Graph.lean').write_text(a)
