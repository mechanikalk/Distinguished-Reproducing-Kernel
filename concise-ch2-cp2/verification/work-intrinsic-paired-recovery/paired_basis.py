"""Expose the contents of the input predicates, without expanding proof dependencies."""
import argparse
import json
import subprocess
from paired_inventory import ROOT, STATE, require, sha

OLD = ROOT.parent/'work-intrinsic-script-limits'
NEW = {'pr_trial':'PairedRecoverPivot','pr_repeat':'PairedRecoverPivot','pr_basis':'PairedRecoverBuild'}


def source():
    pivot=(ROOT/'PairedRecoverPivot.lean').read_text()
    build=(ROOT/'PairedRecoverBuild.lean').read_text()
    header=build[build.index('set_option autoImplicit'):build.index('open RootCell')]
    code='import TurnAdjoint\nimport Lean\n'+header+'open NativeIncidencePlane (Same)\n'
    code+=pivot[pivot.index('def pr_trial'):pivot.index('theorem pr_edge')]
    code+=build[build.index('def pr_basis'):build.index('theorem pr_frame')]
    code+=r"""
open Lean Elab Command
set_option maxHeartbeats 0
run_cmd do
  let env ← getEnv
  let (_, found) := ((CollectAxioms.collect `ROOTNAME).run env).run {}
  unless found.axioms.isEmpty do throwError "Unexpected axioms"
  for n in found.visited.toArray.qsort Name.lt do
    let some c := env.checked.get.find? n | throwError "Missing declaration {n}"
    let owner := ((env.getModuleIdxFor? n).map (fun i => env.header.moduleNames[i]!)).getD `Local
    let k ← match c with
      | .thmInfo _ => pure "theorem"
      | .defnInfo _ => pure "definition"
      | .inductInfo _ => pure "inductive"
      | .recInfo _ => pure "recursor"
      | .ctorInfo _ => pure "constructor"
      | _ => throwError "Unexpected kind for {n}"
    let fmt ← liftTermElabM do
      return (← Meta.ppExpr ((c.value? true).getD c.type)).pretty 96
    let deps := (c.getUsedConstantsAsSet.toArray.qsort Name.lt).map Name.toString
    IO.println ("BASIS " ++ (toJson (n.toString,owner.toString,k,fmt,deps)).compress)
end ENDNAME
""".replace('ROOTNAME', STATE+'Joint.pr_basis').replace('ENDNAME',STATE+'Joint')
    return code


def scan():
    data=source()
    ret=subprocess.run(['sh','lean.sh','-s','131072','--stdin'],cwd=OLD,input=data,text=True,
                       stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    require(ret.returncode==0,ret.stdout[:2000])
    rows={}
    for line in ret.stdout.splitlines():
        require(line.startswith('BASIS '),line[:400])
        n,(m,(k,(s,deps)))=json.loads(line[6:])
        if m=='Local':
            m=NEW[n.rsplit('.',1)[-1]]
        require(n not in rows,n)
        rows[n]={'module':m,'kind':k,'expression':s,'dependencies':deps}
    return dict(digest=sha(data.encode()),root=STATE+'Joint.pr_basis',entries=rows)


def validate(report, closure):
    require(report['digest']==sha(source().encode()) and report['root']==STATE+'Joint.pr_basis','basis digest')
    rows=report['entries']
    init={n for n,v in rows.items() if v['module'].startswith('Init.')}
    require(init==set('And Eq Exists False Iff Ne Not Or And.intro Eq.refl Exists.intro Iff.intro Or.inl Or.inr'.split()),
            'logical vocabulary')
    project=rows.keys()-init
    require(len(project)==25 and sum(rows[n]['kind']=='definition' for n in project)==17,
            'predicate vocabulary')
    require(all(v['kind'] in ('inductive','constructor','definition') and v['expression']
                and set(v['dependencies'])<=rows.keys() for v in rows.values()), 'unexpected dependencies')
    seen=set()
    stack=[report['root']]
    while stack:
        n=stack.pop()
        if n in seen:
            continue
        seen.add(n)
        stack.extend(rows[n]['dependencies'])
        if rows[n]['kind']=='inductive':
            stack.extend(x for x in rows if x.startswith(n+'.') and rows[x]['kind']=='constructor')
    require(seen==rows.keys(),'unreachable vocabulary')
    if closure is not None:
        for n,v in rows.items():
            require(closure['terms'][n][:2]==[v['module'],v['kind']], 'unreplayed source '+n)
    return project


def render(report,closure):
    project=validate(report,closure)
    rows=report['entries']
    def short(n):
        return n.rsplit('.',2)[-2]+'.mk' if n.endswith('.mk') else n.rsplit('.',1)[-1]
    out=['# The assumptions in `pr_basis`', '',
         'The theorem takes a type `X`, a binary relation `Q`, and three points `e f o`. '
         'Its premise has ten conjuncts. The first eight give the initial geometric frame. '
         'The ninth asks for two-step coverage. The tenth asks for one of these motions to '
         'end incident to the start while its intermediate point has no self-incidence.', '',
         'Expanding the premise reaches 17 project definitions and four structures with their '
         'four constructors. The other 14 declarations belong to Lean’s logical vocabulary. '
         'There is no field, number type, order, scalar operator or theorem in this dependency set. '
         'The project predicates include universal quantification over points and relations. '
         'They are substantive conditions.', '',
         'The entries below give definition bodies and the types of the structures and constructors. '
         'The short names omit namespace prefixes. [The complete index](paired-basis.json) '
         'retains the qualified names and lists the immediate dependencies.', '']
    ordered=[STATE+'Joint.'+x for x in ['pr_basis','pr_repeat','pr_trial']]
    ordered.extend(sorted(project-set(ordered),key=short))
    for n in ordered:
        v=rows[n]
        out.extend(['## `'+short(n)+'`','', v['kind'].capitalize()+' in `'+v['module']+'`','',
                    '```lean',v['expression'],'```',''])
    out.extend(['## Lean logic','', ', '.join('`'+n+'`' for n in sorted(rows.keys()-project))+'.','',
                'The inventory covers named constants. Lean’s type theory, binders, universe rules, '
                'definitional equality and kernel remain the foundation for these checks.', ''])
    return '\n'.join(out)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--save', action='store_true')
    args=parser.parse_args()
    report=scan()
    text=render(report,None)
    for name,body in [('paired-basis.json', json.dumps(report,indent=1,ensure_ascii=False)+'\n'),
                      ('paired-basis.md',text)]:
        if args.save:
            (ROOT/name).write_text(body)
        require((ROOT/name).read_text()==body,'basis mismatch '+name)
    print('Indexed all',len(report['entries']),'input declarations including Lean logic.')
