"""Expose the definitions used in the hypotheses and conclusions of the joint package.
Read an offline index by default. With --source use the same pinned upstream
imports and concatenated .lean files as the kernel runner. With --compiled
use local build products to compare the two elaborations.
"""
import argparse, json, hashlib, re, subprocess
from pathlib import Path

root = Path(__file__).resolve().parent
datafile = root / 'joint-inputs.json'
note = root / 'INPUTS.md'
profile = 'Concise.NativeIncidenceDiagram.LocalBook.Profile.'
state = profile+'OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.'
anchors = [state+key for key in (
    'Start','DiagonalClosed','Joint.joint_bound','Temperature.Decays',
    'Positive.positive_four','Temperature.Response','ReturnsAt','WholeComparison',
    'ScriptSign.script_sign_history','Joint.joint_tests','Joint.joint_trace',
    'Range.Fixed','Range.Unique','VerifiedBit','Range.Early','Repeat.Law'
)] + [profile+'Flow.ClosedTable']
# Only follow definitions and inductive data here. This measures the
# vocabulary of the formulas, separately from their proofs.
extract = r"""
open Lean Elab Command
set_option maxHeartbeats 0
set_option maxRecDepth 40000
run_cmd do
  let env ← getEnv
  let mut pending : List Name := [NAMES]
  let mut seen : NameSet := {}
  while !pending.isEmpty do
    let n := pending.head!
    pending := pending.tail!
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.find? n | throwError "Unresolved input name {n}"
    let mut exprs := #[c.type]
    let mut extra := #[]
    match c with
    | .defnInfo v => exprs := exprs.push v.value
    | .inductInfo v => extra := v.ctors.toArray
    | .ctorInfo _ | .recInfo _ => pure ()
    | .thmInfo _ => continue
    | _ => throwError "Unexpected input declaration {n}"
    let mut deps : NameSet := {}
    for e in exprs do
      for d in e.getUsedConstants do deps := deps.insert d
    for d in extra do deps := deps.insert d
    let next := deps.toList.filter fun d =>
      if !Name.isPrefixOf `Concise d then false else
      match env.find? d with
      | some (.thmInfo _) => false
      | _ => true
    pending := next ++ pending
    let mut terms := #[]
    for e in exprs do
      let doc ← liftTermElabM do
        withOptions (fun o => (o.setBool `pp.proofs true).setBool `pp.fullNames true) do
          return (← Meta.ppExpr e).pretty 114
      terms := terms.push doc
    let names := next.toArray.map Name.toString
    IO.println ("DEFINITIONS " ++ (toJson #[toJson n.toString, toJson terms, toJson names]).compress)
""".replace('NAMES',', '.join('`'+n for n in anchors))

def run(compiled):
    if compiled:
        src = 'import JointEntry\nimport Lean\n'
        cwd = root
    else:
        runner=(root/'run_joint.py').read_text()
        mods=(root/'growth-modules.txt').read_text().splitlines()
        mods+=re.search(r"^extra='([^']+)'\.split\(\)",runner,re.M)[1].split()
        if len(set(mods))!=404 or set(mods)!={p.stem for p in root.glob('*.lean')}:
            raise ValueError('local sources changed')
        parts=['import TurnAdjoint\nimport GrowthModel\nimport Lean\n']
        for m in mods:
            parts.append(re.sub(r'^(?:import [^\n]*\n)+','',(root/(m+'.lean')).read_text()))
        src='\n'.join(parts)+'\n'
        cwd = root.parent/'work-intrinsic-script-limits'
    check=subprocess.run(['sh','lean.sh','--stdin'],input=src+extract,text=True,cwd=cwd,
                         stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    out={}
    for line in check.stdout.splitlines():
        if line.startswith('DEFINITIONS '):
            n, terms, names = json.loads(line[len('DEFINITIONS '):])
            if n in out: raise ValueError(n)
            out[n]=dict(type=terms[0], body=terms[1] if len(terms)>1 else None, uses=sorted(names))
        elif 'does not depend on any axioms' not in line:
            print(line)
    check.check_returncode()
    return dict(sorted(out.items()))


def reach(data, start):
    pending=list(start)
    visited=set()
    while pending:
        n=pending.pop()
        if n in visited: continue
        visited.add(n)
        pending.extend(data[n]['uses'])
    return visited

def short(s):
    for prefix in (state,state.rsplit('Selection.',1)[0],profile,
                   'Concise.NativeIncidenceDiagram.LocalBook.',
                   'Concise.NativeIncidenceDiagram.', 'Concise.NativeIncidencePlane.'):
        s=s.replace(prefix,'')
    return s

def pretty(s):
    import textwrap
    return textwrap.fill(' '.join(short(s).split()),width=96,subsequent_indent='  ',
                         break_on_hyphens=False,break_long_words=False)

def describe(data,n):
    term=data[n]['body']
    if term is None and n+'.mk' in data:
        return short(n)+'.mk',data[n+'.mk']['type']
    if term is None: return short(n),data[n]['type']
    return short(n),term

def render(data):
    start=sorted(n for n in reach(data,anchors[:1]) if not n.endswith('.mk'))
    if len(start)!=19 or sum(n+'.mk' in data for n in start)!=4:
        raise ValueError('Start vocabulary has changed')
    lines=['# What enters the joint comparison', '',
           'The 19 names in `Start` consist of 15 definitions and four structures. '
           'The constructor of `WeakSketch` carries ten fields. `Commute` and '
           '`ContactUnit` bring the total to twelve claims. Reconstructing the table also '
           'uses agreement with `Build`. See [the separate readings](fold/JointFold.lean#L69).','',
           'This list follows references in Lean types and defining expressions, including the '
           'constructors of inductive declarations. It counts the vocabulary of formulas. '
           'It does not count independent conditions or infer which conditions are necessary. '
           'Only names in `Concise` are followed here. Proofs and external terms belong to '
           'the [kernel inventory](joint-closure.json).','',
           '## The original presentation','',
           '| Name | Kind | Other names used directly |','|---|---|---|']
    for n in sorted(start,key=short):
        struct=n+'.mk' in data
        refs=set(data[n]['uses'])
        if struct: refs.update(data[n+'.mk']['uses'])
        refs.difference_update([n,n+'.mk'])
        label='structure' if struct else 'definition'
        lines.append('| `'+short(n)+'` | '+label+' | '+
                     (', '.join('`'+short(k)+'`' for k in sorted(refs,key=short)) or '—')+' |')
    lines+=['','## Comparison with other formulas','',
            f'The {len(anchors)} formulas below reach {len(data)} distinct declarations in total. '
            'The counts overlap and include each formula itself. For example, `Start` '
            'reaches 23 declarations when the four constructors are counted separately. '
            'The full names, definitions, types, and immediate references are in '
            '[joint-inputs.json](joint-inputs.json).','',
            '| Formula | All declarations reached |','|---|---:|']
    lines+=['| `'+short(n)+'` | '+str(len(reach(data,[n])))+' |' for n in anchors]
    lines+=['','## Formulas for inspection','',
            'These are Lean pretty prints with namespace prefixes shortened and line breaks '
            'adjusted for reading. Structures are displayed by their constructor types. '
            'Use `python3 -B joint_inputs.py --query NAME` for any name.','']
    for n in anchors+[n for n in sorted(start,key=short) if n not in anchors]:
        label,s=describe(data,n)
        lines+=['### `'+label+'`','','```lean',pretty(s),'```','']
    return '\n'.join(lines)

def validate(data):
    if reach(data,anchors)!=set(data): raise ValueError('not the exact graph')
    if any(sorted(set(x['uses']))!=x['uses'] for x in data.values()):
        raise ValueError('repeated edge')
    audit=root/'joint-audit.json'
    if audit.exists():
        saved=json.loads(audit.read_text())
        for fn,d in saved['sources'].items():
            if hashlib.sha256((root/fn).read_bytes()).hexdigest()!=d: raise ValueError(fn)
        missing=set(data).difference(saved['terms'])
        if missing: raise ValueError(sorted(missing))

def save(data):
    validate(data)
    md=render(data)
    datafile.write_text(json.dumps(data,ensure_ascii=False,indent=2)+'\n')
    note.write_text(md)

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    mode=ap.add_mutually_exclusive_group()
    mode.add_argument('--source',action='store_true')
    mode.add_argument('--compiled',action='store_true')
    ap.add_argument('--query')
    ap.add_argument('--save',action='store_true')
    a=ap.parse_args()
    if a.save and not a.source: ap.error('--save requires --source')
    if a.source or a.compiled:
        data=run(a.compiled)
        if a.save: save(data)
        if data!=json.loads(datafile.read_text()): raise ValueError('definitions differ')
    else:
        data=json.loads(datafile.read_text())
    validate(data)
    if note.read_text()!=render(data): raise ValueError('stale input notes')
    if a.query:
        hits=[n for n in data if a.query.lower() in n.lower()]
        if not hits: raise SystemExit('No matching name')
        for n in hits:
            print(n)
            print(describe(data,n)[1])
            print('Direct references',*data[n]['uses'],sep='\n  ')
    else:
        print('Confirmed',len(data),'declarations for',len(anchors),'formulas including 19 names in Start.')

if __name__=='__main__':
    main()
