"""Verify archived theorem types even where the two pretty printers disagree."""
import json, re, subprocess
from history_candidates import ROOT,PREV,EXTRA,require

def terms(candidates):
    checks={}
    for name,row in candidates['selected'].items():
        if row['match']!='name_only':
            continue
        header,ty=row['statement'].split(' : ',1)
        header=header.lstrip('@')
        levels=header[len(name):]
        require(header.startswith(name) and re.fullmatch(r'(\.\{[\w ,]+\})?',levels),name)
        # Lean expects the levels of pattern constructors to be inferred.
        ty=re.sub(r'(\| (?:Prod\.mk|List\.cons|List\.nil))\.\{[0, ]+\}',r'\1',ty)
        checks[name]='private theorem OldType.check'+str(len(checks))+levels+' : '+ty+' := @'+name+levels
    return checks

if __name__=='__main__':
    candidates=json.loads((ROOT/'candidates.json').read_bytes())
    checks=terms(candidates)
    code='\n'.join(['import '+m for m in EXTRA+['TurnAdjoint','GrowthModel','Lean']]+[
        'set_option maxRecDepth 16000','set_option maxHeartbeats 0',*checks.values()])
    ret=subprocess.run(['sh','lean.sh','-s','131072','--stdin'],input=code,text=True,cwd=PREV,
                       stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    if ret.returncode: print(ret.stdout[:2000])
    ret.check_returncode()
    print('Checked',len(checks),'archived statements against the proof constants')
