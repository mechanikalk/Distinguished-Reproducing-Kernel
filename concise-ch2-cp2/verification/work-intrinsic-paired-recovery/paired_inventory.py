"""Index all submitted declarations after running replay_paired.py --save.

Use --save to write the inventories. With no options, verify both saved files.
Only newly encountered upstream types require the original Lean installation.
"""
import argparse
from history_candidates import EXTRA, SIGNED
from history_signatures import terms as old_types
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import subprocess
import textwrap
import zipfile

ROOT = Path(__file__).resolve().parent
BASELINE = SIGNED
CONTACT = '73e2eb5ed6db81d058cedfd043cf8bd1a6d8698924a417c226d3c5d8c26dfafc'
PREVIOUS = 'work-intrinsic-signed-diagonal/'
JOINT = 'a9d0a7882258bf6f629c3e771e80e4b779ba1af2c56c7d47db42572f69beb374'
COLUMNS = ['module', 'kind', 'type']
STATE = ('Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.'
         'Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.')


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def add_rows(terms, report):
    require(report['imports'] == report['trust'] == 0 and report['control_rejected'],
            'missing empty replay or negative control')
    for row in report['rows']:
        n = row['name']
        require(not row['axioms'] and n not in terms, 'axioms or duplicate name in '+n)
        require(row['is_theorem'] == (row['kind'] == 'theorem'), 'wrong kind for '+n)
        terms[n] = [row[k] for k in COLUMNS]


def baseline():
    """Recover all previous types, retaining the historical name basis from the earlier archive."""
    path = ROOT/'SignedDiagonal.zip'
    require(sha(path.read_bytes()) == BASELINE, 'baseline archive')
    with zipfile.ZipFile(path) as z:
        def read(name):
            return z.read(PREVIOUS + name)
        old = json.loads(read('signed-closure.json'))
        report = json.loads(read('signed-audit.json'))
        require(old['columns'] == COLUMNS and old['replay_input'] == report['replay_input']
                and sha(read('signed-audit.json')) == old['audit_sha256']
                and old['baseline_sha256'] == sha(read('ContactSelection.zip')) == CONTACT
                and sha(read('JointAdjoints.zip'))==JOINT,
                'baseline provenance')
        terms = old['terms']
        require(len(terms) == old['submitted'] == len(report['terms'])
                and terms.keys() == set(report['terms'])
                and Counter(v[1] for v in terms.values()) == old['kinds']
                and old['kinds']['theorem'] == report['proofs'], 'baseline closure')
        previous_rows = {}
        add_rows(previous_rows, report)
        require(all(terms[n] == t for n,t in previous_rows.items()), 'baseline root types')
        for name, expected in report['sources'].items():
            require(sha((ROOT/name).read_bytes()) == expected, 'changed inherited source '+name)
    with zipfile.ZipFile(ROOT/'JointAdjoints.zip') as z:
        basis = json.loads(z.read('work-intrinsic-joint-adjoints/joint-basis.json'))
    return terms, basis


def upstream(missing):
    if not missing:
        return {}
    # Use only the pinned imports, and collect types solely for the requested names.
    candidates = json.loads((ROOT/'candidates.json').read_bytes())
    code = '\n'.join(['import '+m for m in EXTRA+['TurnAdjoint','GrowthModel','Lean']] + [
        'set_option maxRecDepth 16000','set_option maxHeartbeats 0',*candidates['directives']])
    code += r"""
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let wanted := Std.HashSet.ofArray (MISSING : Array String)
  for (n,c) in env.checked.get.constants.toList do
    unless wanted.contains n.toString do continue
    let owner := ((env.getModuleIdxFor? n).map (fun i => env.header.moduleNames[i]!)).getD `GeneratedEquations
    let k ← match c with
      | .thmInfo _ => pure "theorem"
      | .defnInfo _ => pure "definition"
      | .inductInfo _ => pure "inductive"
      | .recInfo _ => pure "recursor"
      | .ctorInfo _ => pure "constructor"
      | .opaqueInfo _ => pure "opaque"
      | _ => throwError "Unexpected kind for {n}"
    let ty ← liftTermElabM do
      withOptions (fun opt => opt.setBool `pp.proofs true) do
        return (← Meta.ppExpr c.type).pretty 110
    IO.println ("TERM " ++ (toJson #[n.toString,owner.toString,k,ty]).compress)
""".replace('MISSING', '#'+json.dumps(sorted(missing), ensure_ascii=False))
    ret = subprocess.run(['sh', 'lean.sh', '--stdin'], input=code, text=True,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                         cwd=ROOT.parent/'work-intrinsic-script-limits')
    require(ret.returncode == 0, ret.stdout[-2000:])
    result = {}
    for line in ret.stdout.splitlines():
        if line.startswith('TERM '):
            n, mod, k, ty = json.loads(line[5:])
            require(n in missing and n not in result, 'unexpected upstream type '+n)
            result[n] = [mod, k, ty]
    require(missing == result.keys(), 'missing upstream types '+str(sorted(missing-result.keys())[:5]))
    return result


def index(audit, cached=None):
    for name, expected in audit['sources'].items():
        require(sha((ROOT/name).read_bytes()) == expected, 'changed source '+name)
    terms, basis = baseline()
    names = set(audit['terms'])
    require(len(names) == len(audit['terms']) and len(terms) == audit['prior_terms']
            and terms.keys() <= names and sorted(names-terms.keys()) == audit['new_terms'],
            'inconsistent combined term set')
    add_rows(terms, audit)
    missing = names-terms.keys()
    if cached is None:
        extra = upstream(missing)
    else:
        # Offline consistency check only. The normal inventory command obtains these types from Lean.
        extra = {n:cached[n] for n in missing}
        for n,(mod,kind,ty) in extra.items():
            require(mod in audit['owners'] and kind in {
                'theorem','definition','inductive','recursor','constructor','opaque'
            } and isinstance(ty,str) and ty.strip(), 'unexpected upstream type '+n)
    terms.update(extra)
    candidates = json.loads((ROOT/'candidates.json').read_bytes())
    selected = candidates['selected']
    require(audit['historical_roots']==sorted(selected) and
            audit['archived_signatures_checked']==sorted(old_types(candidates)), 'selected roots')
    require(all(n in terms and terms[n]==[row['module'],'theorem',row['type']]
                for n,row in selected.items()),'type or attribution of historical roots')
    require({n for n,t in terms.items() if t[0]=='GeneratedEquations'}==set(candidates['generated']),
            'generated names')
    require(not any('CaptureEarlier' in n or 'OldType.check' in n for n in names),'aliases')
    kinds = Counter(t[1] for t in terms.values())
    require(names == terms.keys() and len(names)+audit['generated'] == audit['checked'],
            'incomplete closure')
    require(kinds['theorem'] == audit['proofs'] and audit['declarations'] == len(audit['rows'])
            and audit['theorems'] == sum(t['is_theorem'] for t in audit['rows']), 'declaration counts')
    require(not names.intersection({'propext','Quot.sound','Classical.choice','sorryAx'})
            and not kinds['axiom'], 'axiom in replay')
    older = {n for n,t in basis['entries'].items() if t['report'] is not None}
    with_axioms = {n for n in older if basis['entries'][n]['axioms']}
    known, added = set(candidates['previous']),set(selected)
    require(known.isdisjoint(added) and known|added == older&names,'historical coverage')
    rest = candidates['residual']
    require(set(rest)==older-names and len(rest)==3074,'outside this replay')
    require(all(basis['entries'][n]['statement']==v['statement'] for group in (rest,selected)
                for n,v in group.items()), 'archive statements')
    require(all(terms[n][1]=='theorem' and
                basis['entries'][n]['statement'].strip()==terms[n][2].strip() for n in known),'prior matches')
    hist = dict(added=len(added), previous=len(known),rechecked=len(old_types(candidates)),
                replayed=len(added|known), reports=len(basis['reports']), distinct_names=len(older),
                names_outside_replay=len(older-names), names_with_axioms=len(with_axioms),
                names_with_axioms_outside_replay=len(with_axioms-names))
    return dict(replay_input=audit['replay_input'], audit_sha256=sha((ROOT/'paired-audit.json').read_bytes()),
                baseline_sha256=BASELINE, submitted=len(names), kinds=dict(sorted(kinds.items())),
                generated_recursors=audit['generated'], additional_upstream=sorted(extra),
                historical_name_comparison=hist, columns=COLUMNS, terms=dict(sorted(terms.items())))


def markdown(audit, result):
    modules = {}
    for row in audit['rows']:
        modules.setdefault(row['module'], []).append(row)
    hist = result['historical_name_comparison']
    out = ['# Recovering a normalized frame from paired motions', '',
           f"The {len(modules)} new modules contain {audit['theorems']} theorems and "
           f"{audit['declarations']-audit['theorems']} definitions. Every declaration has an empty axiom list. "
           "Each theorem retains the hypotheses shown in its type. Recording a proof at every finite depth "
           "still uses the stated whole comparison condition.", '',
           f"The [combined inventory](paired-closure.json) covers {result['submitted']:,} submitted declarations "
           f"including {audit['proofs']:,} theorem statements. The [kernel replay](paired-audit.json) also "
           f"generated {audit['generated']} additional recursors. These are counted separately.", '',
           f"The {hist['reports']} earlier reports in [the historical comparison](JointAdjoints.zip) contain "
           f"{hist['names_outside_replay']:,} theorem names outside this replay. Of those, "
           f"{hist['names_with_axioms_outside_replay']:,} had axiom dependencies in the earlier reports. "
           f"This audit adds {hist['added']:,} earlier theorems. For {hist['rechecked']} discrepancies in "
           "printing, Lean checked the original types against the current proof terms. "
           "The archived and current statements are in [the historical inventory](candidates.json).", '',
           'The inherited types come from [the pinned signed archive](SignedDiagonal.zip). '
           'The index shortens the common namespace prefix and normalizes whitespace. '
           'The JSON preserves the original Lean pretty-printed types.', '',
           '| Module | Theorems | Definitions |', '|---|---:|---:|']
    for mod, rows in sorted(modules.items()):
        k = sum(t['is_theorem'] for t in rows)
        out.append(f'| [{mod}](#{mod.lower()}) | {k} | {len(rows)-k} |')
    for mod, rows in sorted(modules.items()):
        src = (ROOT/(mod+'.lean')).read_text()
        lines = {m[1]:src.count('\n', 0, m.start())+1 for m in
                 re.finditer(r'^(?:def|theorem) (\w+)', src, re.M)}
        out.extend(['', '## '+mod, ''])
        for row in sorted(rows, key=lambda r: lines[r['name'].split('.Joint.')[-1].split('.')[0]]):
            short = row['name'].split('.Joint.')[-1]
            ty = row['type'].replace(STATE, '').replace('Concise.NativeIncidenceDiagram.LocalBook.Profile.', '')
            ty = re.sub(r'\s+', ' ', ty).strip()
            # Wrap at token boundaries only, leaving the full type available for inspection.
            ty = textwrap.fill(ty, width=100, break_long_words=False, break_on_hyphens=False, subsequent_indent='  ')
            out.extend([f"### [`{short}`]({mod}.lean#L{lines[short.split('.')[0]]}) · {row['kind']}", '',
                        '```lean', ty, '```', ''])
    return '\n'.join(out)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--save', action='store_true')
    args = parser.parse_args()
    audit = json.loads((ROOT/'paired-audit.json').read_bytes())
    result = index(audit)
    files = {'paired-closure.json':json.dumps(result, ensure_ascii=False, indent=1)+'\n',
             'paired-inventory.md':markdown(audit, result)}
    for name, content in files.items():
        if args.save:
            (ROOT/name).write_text(content, encoding='utf-8')
        else:
            require((ROOT/name).read_text(encoding='utf-8') == content, 'inventory mismatch '+name)
    print('Indexed', result['submitted'], 'submitted terms,', audit['proofs'], 'theorems,',
          len(result['additional_upstream']), 'additional upstream types.')


if __name__ == '__main__':
    main()
