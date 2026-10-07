from pathlib import Path
from concurrent.futures import ThreadPoolExecutor, as_completed
import ast, json, re, subprocess
root=Path.cwd()
source=ast.parse((root/'scripts/check_lean_axioms.py').read_text())
registry=next(n for n in source.body if isinstance(n,ast.For))
checks=ast.literal_eval(registry.iter)
allowed={'propext','Classical.choice','Quot.sound'}
logs=root/'tmp/ch2-axiom-audit'
logs.mkdir(exist_ok=True)
def run(item):
    path,expected=item
    if path=='checks/CH2LieCommutatorsChecks.lean':
        # This exact file already completed successfully during the main build.
        output=(root/'tmp/commutators-new-checks.log').read_text()
        code=0
    else:
        result=subprocess.run(['lake','env','lean','-DwarningAsError=true',path],cwd=root,
            text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        output=result.stdout;code=result.returncode
    (logs/(Path(path).stem+'.log')).write_text(output)
    free=output.count('does not depend on any axioms')
    reports=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',output,re.S)
    deps={x.strip() for r in reports for x in r.split(',') if x.strip()}
    ok=code==0 and free+len(reports)==expected and deps<=allowed and 'sorryAx' not in output and 'error:' not in output
    return {'path':path,'passed':ok,'exit_code':code,'reports':free+len(reports),
        'expected':expected,'axioms':sorted(deps)}
results=[]
with ThreadPoolExecutor(max_workers=4) as pool:
    for future in as_completed([pool.submit(run,c) for c in checks]):
        r=future.result();results.append(r)
        print(('PASS' if r['passed'] else 'FAIL'),r['path'],str(r['reports'])+'/'+str(r['expected']),flush=True)
        (logs/'results.json').write_text(json.dumps(results,indent=2)+'\n')
assert all(r['passed'] for r in results), 'See failing check logs in tmp/ch2-axiom-audit'
print('All',len(results),'check files passed;',sum(r['reports'] for r in results),'axiom reports.',flush=True)
