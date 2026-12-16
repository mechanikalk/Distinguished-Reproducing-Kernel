"""Independently record every theorem used in the two separate checks."""
from pathlib import Path
import argparse, json, shutil, subprocess, tempfile
from obstruction import replay_counter
import replay_scalars
from replay_reading import ROOT, NS, require, sha, names

def source():
    scalar=replay_scalars.scalar_input()
    counter,keys=replay_counter.assemble()
    i=scalar.index('/-! Construct a new')
    j=counter.index('/-! Construct a new')
    src=scalar[:i]+counter[counter.index('\n\n')+2:j]
    end=scalar.index('  unless !(checked.contains `Nat)')
    audit=scalar[i:end]
    a=counter.index('    if [',counter.index('private def source? ',j))
    b=counter.index('    none\n  return env.header.moduleNames',a)
    m=audit.index('    none\n  return env.header.moduleNames')
    audit=audit[:m]+counter[a:b]+audit[m:]
    target=names([NS+'cpx_arithmetic'])
    more=names([NS+'cf_register'])+', '+', '.join(keys)
    anchor='  let (input, _) ← collectChecked env ['+target+']'
    require(audit.count(anchor)==1,'Changed supplementary proof target')
    audit=audit.replace(anchor,anchor[:-1]+', '+more+']')
    audit=audit.replace('  let (pre, _) ← collectChecked env ['+names([NS+'cpx_setup'])+'] blocked true\n','')
    text=(ROOT/'prior/reading-input.txt').read_text()
    pair=text[text.index('  -- Check both original tables together'):].split('  IO.println ("PAIR_NAMES " ++ (named pairs).compress)')[0]
    return src+audit+'  let allProofs := proofNames.length\n'+pair+(
        '  IO.println ("PAIR_NAMES " ++ (named pairs).compress)\n'
        '  IO.println ("EXTRA_NAMES " ++ (named input.keys).compress)\n')

def check_saved():
    s=source()
    require(s==(ROOT/'paired-extra-input.txt').read_text(),'Changed supplementary input')
    log=(ROOT/'paired-extra.log').read_text().splitlines()
    p=json.loads((ROOT/'paired-extra.json').read_text())
    require(log[0]=='Supplementary input '+sha(s.encode()) and 'Corrupted proof rejected' in log and
        'Verified '+str(len(p['pairs']))+' paired memberships under rf_solution for all n and m' in log,
        'Supplementary receipts')
    sets,pre=replay_scalars.check_saved()
    counter=json.loads((ROOT/'obstruction/counter-names.json').read_text())
    require(set(sets+counter)<=set(p['names']) and set(p['pairs'])<=set(p['names']),'Supplementary coverage')
    require(NS+'cf_register' in p['pairs'] and NS+'Twelve.counterexample' in p['pairs'] and
        NS+'cpx_setup' in p['pairs'] and NS+'cpx_arithmetic' in p['pairs'],'Supplementary results')
    return p

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--save',action='store_true')
    args=ap.parse_args()
    s=source()
    with tempfile.TemporaryDirectory() as temp:
        for f in ['lean.sh','lean_path.txt','forbidden.txt']:
            shutil.copyfile(ROOT/f,Path(temp)/f)
        r=subprocess.run(['sh','lean.sh','-s','131072','--stdin'],cwd=temp,input=s,text=True,
            stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    log=['Supplementary input '+sha(s.encode())]
    data={}
    for line in r.stdout.splitlines():
        if line.startswith('PAIR_NAMES '):
            data['pairs']=json.loads(line.split(' ',1)[1])
        elif line.startswith('EXTRA_NAMES '):
            data['names']=json.loads(line.split(' ',1)[1])
        else:
            log.append(line)
    print('\n'.join(x for x in log if 'does not depend on any axioms' not in x)[:2400])
    require(r.returncode==0 and len(data)==2,'Supplementary check failed')
    for f,b in {'paired-extra-input.txt':s,'paired-extra.log':'\n'.join(log)+'\n',
            'paired-extra.json':json.dumps(data,ensure_ascii=False,indent=2)+'\n'}.items():
        path=ROOT/f
        if args.save:
            path.write_text(b)
        else:
            require(path.read_text()==b,'Replay differs '+f)
    check_saved()

if __name__=='__main__':
    main()
