from pathlib import Path
import hashlib,json,re
T=Path(__file__).resolve().parent;R=T.parents[1];D=T/'canonical-preservation';D.mkdir(exist_ok=True);P=R/'verification/work-native-finite-expansions/checkpoint';C=T/'candidate';F=R/'verification/native-kernel-return-canonical-checkpoint/candidate'
co=json.loads((T/'canonical-source-cohort.json').read_text());mods=co['new_modules'];stems=[m.removeprefix('Concise.') for m in mods]
oldmods=[p.removesuffix('.lean').replace('/','.') for p in co['sources'] if p.removesuffix('.lean').replace('/','.') not in mods];assert len(oldmods)==155
external=[p for p in (T/'LEAN_PATH').read_text().strip().split(':') if not Path(p).is_relative_to(R/'verification')]
for name,pre in [('NEW',[C]),('OLD',[P/'candidate',P/'auxiliary',F]),('MAIN',[F])]:
 (D/(name+'_LEAN_PATH')).write_text(':'.join(map(str,[*pre,*external]))+'\n')
prior=R/'verification/work-native-kernel-return/canonical-preservation'
head=(prior/'support.txt').read_text();head=re.sub(r'def stems : Array String := .*','def stems : Array String := #['+','.join(json.dumps(s) for s in stems)+']',head);(D/'support.txt').write_text(head)
for label,main,selected,count in [('old-frozen155',True,oldmods,5926),('prototype',False,stems,193)]:
 original=(prior/('old-main-Compare.lean' if main else 'prototype-Compare.lean')).read_text();body=original[original.index('run_cmd do'):]
 body=re.sub(r'importModules #\[.*?\] \{\} 0',lambda m: m.group(0),body)
 imports=['Concise'] if main else stems
 old='let old ← liftIO <| importModules #['+','.join('{module := `'+m+'}' for m in imports)+'] {} 0'
 body=re.sub(r'let old ← liftIO <\| importModules #\[.*?\] \{\} 0',old,body)
 body=body.replace('before.size == 5519','before.size == 5926').replace('before.size == 409','before.size == 193')
 body=body.replace('old-main-comparison.json',label+'-comparison.json').replace('Actual main140','Frozen private canonical155')
 params='def selected : Array Name := #['+','.join('`'+m for m in selected)+']\n'
 (D/(label+'-Compare.lean')).write_text(head+params+body)
print('prepared frozen5926 and prototype193 separate environment comparisons')
