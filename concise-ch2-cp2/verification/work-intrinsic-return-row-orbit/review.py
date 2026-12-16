"""Assemble and check the orbit source in one Lean module."""
from replay import ROOT,NS,require,declarations
import subprocess,sys

folder=ROOT/'review'
titles=[
 ('Input','The motion, the orbit and two counting tests'),
 ('Arithmetic','Order and arithmetic on positive contact rows'),
 ('Motion','Order automorphism and fixed points'),
 ('MotionProduct','Comparing two products after a simultaneous step'),
 ('MotionCells','Opposite unit column cells'),
 ('MotionCompare','The fourth root law for observable ratios'),
 ('Orbit','The strictly increasing orbit and necessary fixed point'),
 ('Estimate','Two bounds for changes of separation'),
 ('Lower','Iterating the lower estimate'),
 ('Drive','Walking in increments and decreasing an upper bound'),
 ('Barrier','Arbitrarily small steps and all upper comparisons'),
 ('Limit','Two exact criteria for limits'),
 ('Balance','Identities and comparisons of both readings'),
 ('Read','How far the observation is from the target'),
 ('Six','Strict ordering of six labels'),
 ('Return','Recording and recovery from the edge condition'),
 ('Marks','Comparison with the earlier thermal decay criterion'),
 ('Heat','Decay and observations on the same table'),
 ('MarksHistoryBridge','Identifying the two earlier signed tables'),
 ('MarksHistory','Two actual histories'),
 ('ScheduleBase','Finite avoidance'),
 ('Schedule','Fresh stages with persistent comparisons'),
 ('Persist','Simultaneous growth and decay'),
 ('Models','Two closed solutions with different limits')]

def assemble():
    def source(name):
        return (ROOT/('Track'+name+'.lean')).read_text()
    lines=['import CoordModels\nimport ReturnOrderCounting\nimport ReturnHalfThermal\nimport ReturnResidualAdjoint\nimport ReturnArithmeticBridge\nimport ReturnEntryPairing',
        '/-! Exact balances, growth and the doubled unit. See trq_return and trq_examples.\n'
        '    This file compiles over the preceding development. -/']
    marker='variable {p q r s n g : X}'
    header=source('Input').split(marker)[0]
    lines.append(header[header.index('set_option '):]+marker)
    for i,(name,title) in enumerate(titles,1):
        block=source(name).split(marker)[1].split('#print axioms')[0].strip()
        lines.extend([f'/- {i}. {title} -/',block])
    names=[n[len(NS):] for n,(m,_) in declarations().items() if m in {'Track'+k for k,_ in titles}]
    lines.extend(['\n'.join('#print axioms '+n for n in names),'end '+NS[:-1]])
    return '\n\n'.join(lines)+'\n', [NS+n for n in names]

def check(save=False):
    text,names=assemble()
    file=folder/'Orbit.lean'
    log=folder/'check.log'
    if save:
        folder.mkdir(exist_ok=True)
        file.write_text(text)
        p=subprocess.run(['sh','lean.sh','-s','131072','review/Orbit.lean'],cwd=ROOT,text=True,capture_output=True)
        require(not p.returncode and not p.stderr,p.stdout[:3400]+p.stderr[:500])
        log.write_text(p.stdout)
    require(file.read_text()==text,'Changed review module')
    require(log.read_text().splitlines()==["'"+n+"' does not depend on any axioms" for n in names],
        'Missing axiom check in the unified file')
    print('Checked',len(names),'declarations in one module with',len(text.splitlines()),'lines')

if __name__=='__main__':
    check('--save' in sys.argv)
