"""Assemble and check the normalization source in one Lean module."""
from replay import ROOT,NS,require,declarations
import subprocess,sys

folder=ROOT/'review'
titles=[
 ('Core','Contact reflection, faithfulness and the cyclic paths'),
 ('Literal','The starting sentence and the forgetful implication'),
 ('Origin','The blank row and incoming contact'),
 ('Period','Period at the intermediate mark'),
 ('Phase','Transport of the distinguishing motion'),
 ('Shift','Transport of the shift'),
 ('Turn','Transport of the transverse turn'),
 ('Grid','Recovering the period at all required destinations'),
 ('Select','Normalization and equivalence on the same relation')]

def assemble():
    def source(name):
        return (ROOT/('Unit'+name+'.lean')).read_text()
    literal=source('Input')
    lines=['import ReturnArithmeticCentral',
        '/-! Unit normalization from contacts. Read un_rows and un_iff at the end.\n'
        '    This is a standalone module relative to the earlier Lean build.\n'
        '    Do not import the other Unit modules into this file. -/',
        literal[literal.index('namespace '):].strip()]
    marker='variable {p q r s n g : X}'
    header=source('Core').split(marker)[0]
    lines.append(header[header.index('set_option '):]+marker)
    for i,(name,title) in enumerate(titles,1):
        block=source(name).split(marker)[1].split('#print axioms')[0].strip()
        lines.extend([f'/- {i}. {title} -/',block])
    names=[n[len(NS):] for n,(m,_) in declarations().items() if m in {'Unit'+k for k,_ in titles}]
    lines.extend(['\n'.join('#print axioms '+n for n in names),'end '+NS[:-1]])
    return '\n\n'.join(lines)+'\n', ['Concise.ContactInput.unscaled']+[NS+n for n in names]

def check(save=False):
    text,names=assemble()
    file=folder/'Unit.lean'
    log=folder/'check.log'
    if save:
        folder.mkdir(exist_ok=True)
        file.write_text(text)
        p=subprocess.run(['sh','lean.sh','-s','131072','review/Unit.lean'],cwd=ROOT,text=True,capture_output=True)
        require(not p.returncode and not p.stderr,p.stdout[:3400]+p.stderr[:500])
        log.write_text(p.stdout)
    require(file.read_text()==text,'Changed review module')
    require(log.read_text().splitlines()==["'"+n+"' does not depend on any axioms" for n in names],
        'Missing axiom check in the unified file')
    print('Checked',len(names),'declarations in one module with',len(text.splitlines()),'lines')

if __name__=='__main__':
    check('--save' in sys.argv)
