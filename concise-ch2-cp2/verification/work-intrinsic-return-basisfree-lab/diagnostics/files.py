from pathlib import Path
import re
base=Path('ReturnPureBasis.lean').read_text()
header=base.split("/-- Extend")[0]
end=base[base.rfind('\nend '):]
def save(m,im,body):
    Path(m+'.lean').write_text(header.replace('import ReturnIntersectionMotion','\n'.join('import '+i for i in im.split()))+body.strip()+'\n\n'+'\n'.join('#print axioms '+n for n in re.findall('^(?:theorem|def) (\\w+)', body, re.M))+end)
def rf(name):
    for f in Path('../work-intrinsic-return-reflex').glob('*.lean'):
        t=f.read_text()
        if 'theorem '+name+' ' in t:
            return t[t.index('theorem '+name+' '):].split('\n\n')[0]+'\n\n'
    raise Exception(name)
def audit(m):
    mods=sorted(Path('.').glob('ReturnPureAction*.lean'))
    ns=re.search('namespace (.*)', header).group(1)
    roots=['`'+ns+'.'+x for f in mods for x in re.findall(r'#print axioms (\w+)',f.read_text())]
    a=Path('diagnostics/Deps.lean').read_text().replace('ReturnPureBasis',m).replace('`'+ns+'.pure_change',',\n    '.join(roots))
    Path('diagnostics/DepsAction.lean').write_text(a)
