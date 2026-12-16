"""Recheck the generated helper replacements against pinned theorem types.
Elaboration uses the original libraries. The submitted proofs and their
dependencies are checked in a fresh kernel with no imports at trust zero.
"""
import argparse
import hashlib
import json
import os
import re
import subprocess
import zipfile
import io
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
VERIFICATION = ROOT.parent
UP = VERIFICATION / 'work-intrinsic-script-limits'
BASE = VERIFICATION.parent
LEAN = Path('/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct')
PIN = '83e88c6764fad687130ceaec9ab4936bb33ac20f6234b7acd53fe7d4a84b9714'
PREVIOUS = '2d3661bd9a689651d0e9026d1630a5b4c9b879f705cb280d2e6b4d082b1f8e41'
FILES = ('Helpers.lean',)
PROMISES = ('verified-bit', 'first-step and all radial fixed-state', 'finite-depth')


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def dump(obj):
    return json.dumps(obj, ensure_ascii=False, indent=1)+'\n'


def baseline():
    p = ROOT/'MotionFrame.zip'
    require(sha(p.read_bytes())==PIN,'frame archive')
    with zipfile.ZipFile(p) as zz:
        old_archive=zz.read('work-intrinsic-motion-frame/PairedRecovery.zip')
        previous=json.loads(zz.read('work-intrinsic-motion-frame/replace/replace-history.json'))
    require(sha(old_archive)==PREVIOUS,'paired archive')
    with zipfile.ZipFile(io.BytesIO(old_archive)) as z:
        def read(name):
            return z.read('work-intrinsic-paired-recovery/'+name)
        template = read('legacy/legacy-input.txt').decode()
        candidates = json.loads(read('candidates.json'))
        pins = json.loads(read('legacy/legacy-pins.json'))
        require(sha(read('energy/energy-input.txt'))==pins.pop('../energy/energy-input.txt'), 'earlier input')
        old = json.loads(read('remaining-axioms.json'))['rows']
        names = re.findall(r'^- `(Concise\.[\w.]+)`$',read('remaining-axioms.md').decode(),re.M)
        excluded = read('forbidden.txt').decode().split()
    require(len(old)==2718 and len(names)==len(set(names))==37,'prior inventories')
    require(all(not old[n]['type'] and sorted(old[n]['full'])==candidates['residual'][n]['axioms']
                for n in names),'prior axiom lists')
    require(set(names)==previous['original'].keys()|set(previous['remaining']), 'prior replacements')
    names=sorted(n for n,v in old.items() if not v['type'] and n not in names)
    require(len(names)==265 and all(sorted(old[n]['full'])==candidates['residual'][n]['axioms']
            for n in names),'historical helper names')
    return dict(template=template,pins=pins,old=old,names=names,
                rows={n:candidates['residual'][n] for n in names},excluded=excluded)


def sources(prior):
    declarations={}
    targets={}
    printed=[]
    inputs=[]
    imports=[]
    for file in FILES:
        src=(HERE/file).read_text()
        require(not re.search(r'\b(sorry|axiom|admit|unsafe|partial|native_decide|implemented_by|extern)\b',src),file)
        ns=''
        for i,line in enumerate(src.splitlines(),1):
            prefix=line.split(' ',1)
            if prefix[0]=='import':
                imports.append(prefix[1])
            if prefix[0]=='namespace':
                require(not ns,file)
                ns=prefix[1]
            if prefix[0]=='end':
                require(ns==prefix[1],file)
                ns=''
            if prefix[0]=='theorem':
                name=ns+'.'+prefix[1].split()[0]
                require(ns and name not in declarations,name)
                declarations[name]=dict(file=file,line=i)
                if 'helperType%' in line:
                    old=line.split('helperType% ')[1].split()[0]
                    require(old not in targets and old in prior['names'],old)
                    targets[old]=name
            if line.startswith('#print axioms '):
                printed.append(ns+'.'+line.split()[-1])
        require(not ns,'namespace in '+file)
        inputs.append(re.sub(r'^import .*\n','',src,flags=re.M))
    missing=sorted(set(prior['names'])-targets.keys())
    require(len(declarations)==116 and len(targets)==112 and len(missing)==153,'replacement count')
    require(sum('._simp_' in n for n in targets)==11 and sum('._proof_' in n for n in targets)==94,
            'proof families')
    require(all('._simp_' in n or n.endswith('.injEq') for n in missing),'unresolved types')
    require(set(printed)==set(declarations),'all source checks')
    return declarations,targets,missing,printed,imports,'\n'.join(inputs)


def lean_names(names):
    return ', '.join('`'+n for n in sorted(names))


def make_source(prior):
    declarations,targets,missing,_,_,body=sources(prior)
    template=prior['template']
    header=template[:template.index('private def LegacyCapture.')]
    audit=template[template.index('/-! Construct a new'):]
    checks='\n'.join('#check @'+n for n in sorted(prior['names']))
    original='section\nset_option format.width 120\nset_option pp.universes true\n'+checks+'\nend\n'
    owners=''
    for file in FILES:
        names=lean_names(n for n,v in declarations.items() if v['file']==file)
        owners+='    if ['+names+'].any (fun t => t.isPrefixOf n) then some `Replace.'+file[:-5]+' else\n'
    audit=audit.replace('    if [`Concise.NativeIncidenceDiagram.', owners+'    if [`Concise.NativeIncidenceDiagram.',1)
    audit=audit.replace('some `LegacyGenerated','some `ReplaceGenerated')
    audit=re.sub(r'private def directRoot := .*','private def directRoot := `'+sorted(targets.values())[0],audit)
    names=lean_names(declarations)
    audit=re.sub(r'  let names : Array Name := #[^\n]+','  let names : Array Name := #['+names+']',audit)
    mappings=', '.join('(`'+old+', `'+new+')' for old,new in sorted(targets.items()))
    start='  let mods := (names.filterMap'
    audit=audit.replace(start,'''  let replacements : Array (Name × Name) := #['''+mappings+''']
  for (old,n) in replacements do
    let some (.thmInfo v) := env.checked.get.find? n | throwError "Missing replacement {n}"
    let some (.thmInfo u) := env.checked.get.find? old | throwError "Missing original {old}"
    unless u.levelParams == v.levelParams && u.type == v.type do
      throwError "Exact type mismatch {old}"
  IO.println s!"Compared {replacements.size} original theorem types and universe parameters"
  let missing : Array Name := #['''+lean_names(missing)+''']
  for old in missing do
    let some (.thmInfo u) := env.checked.get.find? old | throwError "Missing original {old}"
    liftTermElabM do
      Meta.forallTelescope u.type fun _ result => do
        let some (ty,l,r) := result.eq? | throwError "Expected equality in {old}"
        unless ty == mkSort .zero do throwError "Expected equality at Prop in {old}"
        if ← Meta.isDefEq l r then throwError "Try reflexivity for {old}"
  IO.println s!"Found {missing.size} outstanding equalities of propositions with distinct sides"
'''+start)
    audit=audit.replace('== 320','== '+str(len(declarations)))
    start='  let mut entries := #[]'
    audit=audit.replace(start,'''  -- Fresh kernel branch, with each original theorem supplied by its new proof.
  let mut restored := checked.toKernelEnv
  let mut substitutions := #[]
  for (old,n) in replacements do
    unless (restored.find? old).isNone do throwError "Prior proof leaked into closure {old}"
    let some (.thmInfo u) := env.checked.get.find? old | throwError "Missing original {old}"
    let v := mkConst n (u.levelParams.map Level.param)
    let d := Declaration.thmDecl {name := old, type := u.type, levelParams := u.levelParams, value := v}
    match restored.addDeclCore 0 d none with
    | .ok after => restored := after
    | .error ex => throwError s!"Replacement rejected for {old}: {← ex.toMessageData {} |>.toString}"
    substitutions := substitutions.push (toJson #[old.toString,n.toString])
  unless restored.constants.toList.length == checked.constants.toList.length + replacements.size do
    throwError "Original name count"
  IO.println s!"Restored {replacements.size} original names by the new proof constants"
'''+start)
    audit=audit.replace('  let (legacy, legacyOwners) ← collectChecked env types.keys blocked false',
                        '  let (legacy, legacyOwners) ← collectChecked env types.keys blocked true')
    audit=audit.replace('("rows", Json.arr rows)','("rows", Json.arr rows), ("restored",Json.arr substitutions)')
    audit=audit.replace('    if m.toString.startsWith "Drk" || m.toString.startsWith "Mathlib" then',
                       '    if ["Drk","Mathlib","Batteries"].any (fun lib => m.toString.startsWith lib) then')
    audit=audit.replace('  let mut entries := #[]','''  let mut entries := #[]
  let mut statements := #[]
  let mut paths := #[]
  for n in names.qsort Name.lt do
    let (deps,_) ← collectChecked env [n] blocked true
    paths := paths.push (Json.mkObj [("root",toJson n.toString),("deps",named deps.keys)])''')
    audit=audit.replace('    entries := entries.push','''    let ty ← liftTermElabM do
      withOptions (fun opt => opt.setBool `pp.proofs true) do
        return (← Meta.ppExpr c.type).pretty 110
    statements := statements.push (toJson #[n.toString,ty])
    entries := entries.push''')
    audit=audit.replace('("entries", Json.arr entries)', '("entries", Json.arr entries), ("types",Json.arr statements), ("paths",Json.arr paths)')
    audit=audit.replace('LEGACY_REPORT','REPLACE_REPORT')
    return header+original+body+'\n'+audit


def run(src,prior):
    for path,digest in prior['pins'].items():
        require(sha((HERE/path).read_bytes())==digest,'historical pin '+path)
    old=json.loads((VERIFICATION/'concise-audit.json').read_bytes())
    for path,digest in old['source_sha256'].items():
        require(sha((BASE/path).read_bytes())==digest,'prior source '+path)
    env=os.environ.copy()
    env.pop('LEAN_SRC_PATH',None)
    libs=[BASE/'.lake/build/lib/lean']
    libs+=[d/'.lake/build/lib/lean' for d in sorted((BASE/'.lake/packages').iterdir())
           if (d/'.lake/build/lib/lean').is_dir()]
    paths=[str(p) for p in libs]+[str(UP),(UP/'lean_path.txt').read_text().strip()]
    env.update(LEAN_SYSROOT=str(LEAN),LEAN_NUM_THREADS='1',LEAN_PATH=':'.join(paths))
    ret=subprocess.run([str(LEAN/'bin/lean'),'-s','131072','-DwarningAsError=true','--stdin'],
                       input=src,cwd=UP,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    if ret.returncode:
        print('\n'.join(x for x in ret.stdout.splitlines() if 'error' in x)[:2100])
        print(ret.stdout[-2000:])
    ret.check_returncode()
    return ret.stdout


def external_index(a):
    out=['# External dependencies of the replacement proofs','',
         'The [kernel report](helpers-audit.json) includes each complete declaration type in '
         '`types`, including the library entries listed here. Each source declaration has '
         'an individual dependency set in `paths`.', '',
         '| Library | Definitions | Theorems | Inductives | Constructors | Recursors | Total |',
         '|---|---:|---:|---:|---:|---:|---:|']
    for lib in ('Batteries','Drk','Mathlib'):
        counts=Counter(k for _,m,k,_ in a['external'] if m.startswith(lib+'.'))
        kinds=['definition','theorem','inductive','constructor','recursor']
        out.append('| '+lib+' | '+' | '.join(str(counts[k]) for k in kinds)+' | '+str(sum(counts.values()))+' |')
    out.extend(['','| Module | Kind | Constant |','|---|---|---|'])
    for n,m,k,ty in sorted(a['external'],key=lambda row:(row[1],row[2],row[0])):
        out.append(f'| `{m}` | {k} | `{n}` |')
    return '\n'.join(out)+'\n'


def index(a,history):
    out=['# Proof replacements on the original syntax','',
         'Each substitution in this table passed an exact Lean expression and universe comparison '
         'and a second submission under its original qualified name. The old axiom lists describe '
         'the displaced proofs. All new entries and helpers have empty axiom lists. '
         'Each dependency count includes the named theorem itself.', '',
         'The [statement comparison](helpers-history.json) preserves every original printed type. '
         'The [replay inventory](helpers-audit.json) includes all 116 root types, the full dependency '
         'sets and the separate substitutions. See the [external constants](helpers-external.md) '
         'for the terms used from Mathlib, Batteries and Drk.', '',
         '| Original theorem | Replacement | Old axioms | Dependencies | Mathlib | Drk | Batteries |',
         '|---|---|---|---:|---:|---:|---:|']
    paths={p['root']:p['deps'] for p in a['paths']}
    libraries={n:m.split('.')[0] for n,m,k in a['entries']}
    for old,n in sorted(a['restored']):
        row=history['declarations'][n]
        href=f"{row['file']}#L{row['line']}"
        libs=Counter(libraries[x] for x in paths[n])
        axes=', '.join('`'+x+'`' for x in history['original'][old]['axioms'])
        out.append(f"| `{old}` | [`{n.split('.')[-1]}`]({href}) | {axes} | {len(paths[n])} "
                   f"| {libs['Mathlib']} | {libs['Drk']} | {libs['Batteries']} |")
    out.extend(['', '## Historical helpers outside this replay', '',
                'In all 153 remaining types, Lean found an equality of propositions whose sides did not pass its definitional equality test. The linked statement comparison includes the original signatures and old axiom lists. No replacement for these names is claimed here.', ''])
    for name in history['remaining']:
        out.append(f'- `{name}`')
    return '\n'.join(out)+'\n'


def parse(text,prior,out):
    declarations,targets,missing,printed,imports,_=sources(prior)
    signatures={}
    clean=[]
    log=[]
    reports=[]
    for line in out.splitlines():
        if line.startswith(('Concise.','@Concise.')):
            name=line.split()[0].lstrip('@').split('.{')[0]
            require(name not in signatures,'duplicate old signature '+name)
            signatures[name]=[line]
        elif line.startswith(' '):
            signatures[name].append(line)
        elif line.startswith('REPLACE_REPORT '):
            reports.append(json.loads(line[len('REPLACE_REPORT '):]))
        elif line.startswith("'Concise."):
            match=re.fullmatch(r"'([^']+)' does not depend on any axioms",line)
            require(match,line[:350])
            clean.append(match[1])
        elif line.strip():
            log.append(line)
    require(set(signatures)==set(prior['names']) and sorted(clean)==sorted(printed),'historical signatures or axiom checks')
    actual={n:'\n'.join(lines).strip() for n,lines in signatures.items()}
    changed=[n for n,v in actual.items() if v!=prior['rows'][n]['statement'].strip()]
    require(not changed,'historical printer mismatch '+str(changed[:8]))
    history=dict(archive=PIN,original={n:prior['rows'][n] for n in sorted(targets)},reproduced=actual,
                 remaining=missing,unresolved={n:prior['rows'][n] for n in missing},
                 imports=imports,declarations=declarations,printed=printed)
    a,=reports
    require(a['imports']==a['trust']==0 and 'Corrupted proof rejected' in log and
            'Found 153 outstanding equalities of propositions with distinct sides' in log,'kernel checks')
    require(set(n for n,m,k in a['entries']).isdisjoint(prior['old']), 'unexpected old dependency')
    require(len(a['restored'])==len(targets) and dict(a['restored'])==targets, 'wrong replacement pairs')
    require(len(a['rows'])==len(declarations) and {r['name'] for r in a['rows']}==declarations.keys()
            and all(r['is_theorem'] and not r['axioms'] for r in a['rows']), 'axiom-free roots')
    memberships=[l for l in log if ' memberships each ' in l]
    require(len(memberships)==3 and all(any(l.startswith(f"Verified {a['proofs']} {tag} memberships each")
            for l in memberships) for tag in PROMISES),'recording scope')
    a.update(control_rejected=True,input_sha256=sha(text.encode()),memberships=memberships,
             history_sha256=sha(dump(history).encode()),
             sources={f:sha((HERE/f).read_bytes()) for f in (*FILES,'replay_helpers.py')})
    return {'helpers-input.txt':text,'helpers-replay.log':'\n'.join(log)+'\n',
            'helpers-audit.json':dump(a),'helpers-history.json':dump(history),
            'helpers-external.md':external_index(a),'helpers-index.md':index(a,history)}


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--save',action='store_true')
    args=parser.parse_args()
    prior=baseline()
    text=make_source(prior)
    print('Replacement input',sha(text.encode()),flush=True)
    results=parse(text,prior,run(text,prior))
    print(results['helpers-replay.log'],end='')
    for f,body in results.items():
        if args.save:
            (HERE/f).write_text(body)
        else:
            require((HERE/f).read_text()==body,'changed saved evidence '+f)

