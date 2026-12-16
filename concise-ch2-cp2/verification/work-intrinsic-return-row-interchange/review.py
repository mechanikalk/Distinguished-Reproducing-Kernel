"""Assemble and check the normalization source in one Lean module."""
from replay import ROOT,NS,require,declarations
import subprocess,sys

folder=ROOT/'review'
titles=[
 ('Live','The five witnesses, contact reflection, and the blank row'),
 ('Literal','Reading the starting condition'),
 ('Core','The contact period without commuting squares'),
 ('Turn','A transverse symmetry from local turns'),
 ('Normalize','The unit and the transverse axis before coordinates'),
 ('Algebra','Deriving the operations before a compatible turn is known'),
 ('Vertical','The same sign on both axes'),
 ('Formula','The comparison before commutativity'),
 ('Swap','Interchanging the two coordinates'),
 ('Select','Equivalence on the same contact relation'),
 ('Tables','Preservation of both readings'),
 ('Phase','Self-adjoint interchange and skew-adjoint quarter turn'),
 ('Return','Recording the recovery and its rules'),
 ('Counter','What fails with a blank transverse mark'),
 ('Models','Two realizations and the failure of the unrestricted test')]

def assemble():
    def source(name):
        return (ROOT/('Inter'+name+'.lean')).read_text()
    literal=source('Input')
    lines=['import UnitReturn\nimport UnitModels',
        '/-! Transverse symmetry from contacts. Start with ixc_select and ixc_return.\n'
        '    This is a standalone module relative to the earlier Lean build.\n'
        '    Do not import the other Inter modules into this file. -/',
        literal[literal.index('namespace '):].strip()]
    marker='variable {p q r s n g : X}'
    header=source('Live').split(marker)[0]
    lines.append(header[header.index('set_option '):]+marker)
    for i,(name,title) in enumerate(titles,1):
        block=source(name).split(marker)[1].split('#print axioms')[0].strip()
        lines.extend([f'/- {i}. {title} -/',block])
    names=[n[len(NS):] for n,(m,_) in declarations().items() if m in {'Inter'+k for k,_ in titles}]
    lines.extend(['\n'.join('#print axioms '+n for n in names),'end '+NS[:-1]])
    return '\n\n'.join(lines)+'\n', ['Concise.ContactInput.transverse']+[NS+n for n in names]

def check(save=False):
    text,names=assemble()
    file=folder/'Interchange.lean'
    log=folder/'check.log'
    if save:
        folder.mkdir(exist_ok=True)
        file.write_text(text)
        p=subprocess.run(['sh','lean.sh','-s','131072','review/Interchange.lean'],cwd=ROOT,text=True,capture_output=True)
        require(not p.returncode and not p.stderr,p.stdout[:3400]+p.stderr[:500])
        log.write_text(p.stdout)
    require(file.read_text()==text,'Changed review module')
    require(log.read_text().splitlines()==["'"+n+"' does not depend on any axioms" for n in names],
        'Missing axiom check in the unified file')
    print('Checked',len(names),'declarations in one module with',len(text.splitlines()),'lines')

if __name__=='__main__':
    check('--save' in sys.argv)
