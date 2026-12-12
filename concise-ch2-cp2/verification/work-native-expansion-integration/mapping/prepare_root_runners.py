"""Write new166 root wrappers without executing any application or audit."""
from pathlib import Path
import io,tokenize,re,hashlib,json
R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2');T=R/'verification/work-native-expansion-integration';Y=R/'verification/work-native-kernel-return'
c=json.loads((T/'canonical-source-cohort.json').read_text());names=[n.removeprefix('Concise.') for n in c['new_modules']]
def numbers(text,changes):
 return tokenize.untokenize([t._replace(string=changes[t.string]) if t.type==tokenize.NUMBER and t.string in changes else t for t in tokenize.generate_tokens(io.StringIO(text).readline)])
for name in ['run_main_audit.py','run_foundation_audit.py']:
 p=T/name;assert not p.exists();text=numbers((Y/name).read_text(),{'155':'166'});compile(text,str(p),'exec');p.write_text(text)
p=T/'apply_candidate.py';assert not p.exists();text=(Y/'apply_candidate.py').read_text();text=numbers(text,{'140':'155','155':'166','15':'11','126':'141','141':'152','35':'27'})
text=text.replace('reviewed155-source','reviewed166-source').replace('native-kernel-return-baseline','native-finite-expansion-baseline').replace('integration-native-kernel-return.json','integration-native-finite-expansion.json')
text=re.sub(r'^NAMES = .*$', 'NAMES = '+repr(names),text,flags=re.M)
text=text.replace("x['before_sha256'] is None","x.get('before_sha256') is None")
a="insertion = old_lines.index('/-! Concise checked interface to the snapshotted CH²/CP² construction.')\n    assert new_lines == old_lines[:insertion] + inserted + [''] + old_lines[insertion:]"
b="insertion = max(i for i,line in enumerate(old_lines) if line.startswith('import ')) + 1\n    assert new_lines == old_lines[:insertion] + inserted + old_lines[insertion:]"
assert text.count(a)==1;text=text.replace(a,b);compile(text,str(p),'exec');p.write_text(text)
print(json.dumps({n:hashlib.sha256((T/n).read_bytes()).hexdigest() for n in ['apply_candidate.py','run_main_audit.py','run_foundation_audit.py']},indent=2))
