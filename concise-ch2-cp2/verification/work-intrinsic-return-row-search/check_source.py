"""Check draft wiring and exact finite cases without invoking Lean."""
import ast
from pathlib import Path
import re
from fractions import Fraction
import replay
from legacy import bridge

ROOT=Path(__file__).resolve().parent

def need(ok,msg):
    if not ok:
        raise ValueError(msg)

def check_sources():
    for p in [*ROOT.glob('*.py'),*(ROOT/'legacy').glob('*.py')]:
        ast.parse(p.read_text(),filename=str(p))
    for p in (ROOT/'lean.sh',ROOT/'diagnostics/quick.sh'):
        need('exec python3 -B "$PWD/lean_guard.py"' in p.read_text(),p.name)
    need('ThreadPoolExecutor' not in (ROOT/'replay.py').read_text(),'parallel build path')
    for p in (ROOT/'premises.py',ROOT/'isolated.py',ROOT/'legacy/bridge.py',ROOT/'legacy/Trial.py'):
        for line in p.read_text().splitlines():
            if 'subprocess.run(' in line or 'subprocess.check_output(' in line:
                need('GUARD+' in line or ('(cmd+' in line and "cmd=['sh','lean.sh']" in p.read_text()),line)
    modules=replay.modules()
    imports={}
    names=[]
    for m,p in modules.items():
        s=p.read_text()
        imports[m]=set(re.findall(r'^import (\w+)',s,re.M))
        own=re.findall(r'^(?:def|theorem) (\w+)',s,re.M)
        need(own==re.findall(r'^#print axioms (\w+)',s,re.M),m)
        need(not re.search(r'\b(axiom|admit|unsafe|sorry|native_decide|partial|noncomputable)\b',s),m)
        names+=own
    need(imports['ProbeSignal']=={'Init'} and imports['ProbeLogic']=={'ProbeSignal'},'small imports')
    need(len(names)==len(set(names))==len(replay.declarations()),'source names')
    todo=set(modules)
    while todo:
        found={m for m in todo if not imports[m]&todo}
        need(found,'Import cycle')
        todo-=found
    program=replay.checked_input()
    need(all(('#print axioms '+n+'\n') in program for n in replay.declarations()),'missing audit root')
    roots,src,reader=bridge.sources(False)
    need('scBridge_closed' in src and 'COUNT' in reader,'comparison wiring')
    need(all(x in src for x in ['scOne_complete','scOne_derivation','scClean_search_iff']),'search')
    print(len(modules),'modules,',len(names),'local names,',len(roots),'comparison names. Source checks only.')

def check_readings(depth=12):
    # Work with exact exponents in base two. x_0=1 and x_(j+1)^4 = 2 x_j.
    # Both numerical candidates are computed independently of the signal.
    lo,hi=[],[]
    exponent=Fraction(0)
    for j in range(depth):
        exponent=(1+exponent)/4
        lo.append(3*exponent)
        hi.append(9*exponent)
        need(lo[j]==1-Fraction(1,4**(j+1)) and hi[j]==3*lo[j],'formula')
        need(0<lo[j]<1<hi[j]<3,'separation')
    cases=0
    for bits in range(1<<depth):
        # Simulate the observed prefix. Compare with direct decoding of its first hit.
        first=next((k for k in range(depth) if bits&(1<<k)),depth)
        prev=Fraction(0)
        seen=False
        for j in range(depth):
            seen=seen or bool(bits&(1<<j))
            x=hi[j] if seen else lo[j]
            need(prev<x<3 and (x>1)==(first<=j),'growth or crossing')
            prev=x
            cases+=1
    print(1<<depth,'binary prefixes,',cases,'stage checks. No infinite-limit claim.')

if __name__=='__main__':
    check_sources()
    check_readings()
