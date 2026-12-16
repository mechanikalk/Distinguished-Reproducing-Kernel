"""Refresh explicitly current prose and append the exact defining-companion scope."""
from common import R,B,DOCS,need

def changes(c):
 out={};counts=c['counts'];stages=c['application']['stages'];links=c['contract']['expected_current_links']
 note=f"""

## Native defining companion proposition

The current checked development contains {counts['source_files']} Lean sources,
{counts['public_theorems']:,} public theorem reports and {counts['owned_declarations']:,}
module-owned declarations ({counts['owned_theorems']:,} theorems). All {stages}
historical drafts have audited integrated successors; {links} integration manifests
link to the fresh main audit. Source coverage remains 35 complete named
assertions, 136 proved components and three separately checked corrections.
All 695 source-record statuses remain unchanged; this integration adds no
newly mapped whole manuscript assertion.

The complete defining companion proposition is now an encoded generic
unique-pair problem. For every complex determinant value and every unit vector
in complex dimension two, there exists exactly one orthogonal companion with
that determinant. The problem contains the universal parameters, unit premise,
existential pair, both output equations and uniqueness. No nonzero coordinate
or determinant restriction has been added; a zero determinant is allowed.
This is companion uniqueness for each parameter choice, not uniqueness of the
primitive realization, initial state or mathematical universe.

The executable rule checks explicit polynomial linear combinations of equality
premises with exact coefficient-list lengths. A uniform soundness proof derives
existence from the supplied witnesses and uniqueness from the supplied ideal
identities. Problem and certificate numeral encodings have unconditional exact
decode/encode laws and injectivity for arbitrary indices and lists. Raw checking
decodes both complete objects before running the generic checker; malformed or
extra payloads are rejected. No theorem-name opcode or assumed target truth is
used. The four new core/codec modules have empty builtin and independently
memoized axiom sets, including generated declarations. The fresh isolated
foundation audit now covers {counts['foundation_modules']} modules and
{counts['foundation_declarations']:,} declarations ({counts['foundation_theorems']:,}
theorems), all with empty axiom sets inside the trusted Lean kernel.

The existing execution datum carries the actual problem and certificate
numeral sections, every original source section and all arbitrary complex
valuation registers. Native universal and unique-existence quantifiers range
over actual scalar sections, with exact assignment and section equality.
Acceptance supplies truth through generic semantics. The same admission,
successor and events preserve the packet through its complete history and
four-return cycle. Arbitrary accepted-code soundness does not call the fixed
companion certificate; the dedicated existence endpoint does supply that
certificate. Inherited state-context dependency paths remain explicitly
reported, rather than being claimed absent from the scalar substrate.

The earlier native quadrance/spread schema remains intact. This new complete
companion clause is progress toward the full reproductive Specification; its
kernel, phase, direction and arbitrary section-expansion clauses remain
separate work. Primitive realization coverage and the intended larger
uniqueness theorem also remain open. Complex scalars, field/star/module laws,
section semantics, Mathlib and the measured logical foundations of the
interpretation remain. This does not establish an axiom-free foundation for
all mathematics or derive Lean's checking rules from the datum.

All 5,192 previously owned declarations retain their compiled statements,
bodies, ownership and axiom sets; no old mathematical module source is changed.
Historical proof packages, stages and claims remain preserved. The original
1,830-file snapshot is reported literally, including metadata drift; all 1,823
nonmetadata originals and all 461 copied Drk files are independently rechecked.
This work did not edit the original development or any expected snapshot hash.
"""
 old_heading='## Native geometric formula membership'
 new_heading='## Native defining companion proposition'
 for rel in DOCS:
  text=(B/rel).read_text();need(new_heading not in text,'Documentation already finalized')
  need(text.count(old_heading)==1,'Missing unique prior130 checkpoint section')
  prefix,historical=text.split(old_heading,1)
  historical=historical.replace('The current checked development contains 130 Lean sources,',
   'At the preserved 130-source checkpoint, the checked development contained 130 Lean sources,',1)
  def replace_once(before,after):
   nonlocal prefix
   need(prefix.count(before)==1,'Missing unique current prose: '+before);prefix=prefix.replace(before,after)
  if rel=='README.md':
   for before,after in [('3,335 public-namespace',f"{counts['public_theorems']:,} public-namespace"),('5,192 declarations',f"{counts['owned_declarations']:,} declarations"),('3,629 theorems',f"{counts['owned_theorems']:,} theorems")]:replace_once(before,after)
   replace_once('owned by the eleven core modules',f"owned by the {counts['foundation_modules']} core modules")
   replace_once('`make foundation` independently checks 549\ndeclarations in eleven constructive modules, including 186 theorems;',f"`make foundation` independently checks {counts['foundation_declarations']:,}\ndeclarations in {counts['foundation_modules']} constructive modules, including {counts['foundation_theorems']:,} theorems;")
   replace_once('All 122 certificate-route and 231 construction-route',f"All {counts['certificate_routes']} certificate-route and {counts['construction_routes']} construction-route")
   replace_once('Its 5,853-module compiled import inventory',f"Its {c['report']['import_report']['module_count']:,}-module compiled import inventory")
   replace_once('The 116 historical drafts with integrated successors under `staging/`',f"The {stages} historical drafts with integrated successors under `staging/`")
  if rel=='docs/concise-obligations.md':
   replace_once('Certificates for the remaining complete geometric claims and the full datum specification remain open.',
    'The complete companion clause is also an internally encoded generic unique-pair problem: every unit complex two-vector and every complex determinant value have exactly one orthogonal companion with that determinant. Checked equality-premise certificates supply its existence and uniqueness, and exact problem/certificate codes have native scalar-section interpretation and reproductive membership. The remaining kernel, phase, direction and full section-expansion clauses, and other complete geometric claims, remain open.')
   replace_once('The fresh isolated foundation audit covers 14 constructive modules without Mathlib/Lake; all 1,041 declarations (387 theorems) have empty axiom sets.',
    f"The fresh isolated foundation audit covers {counts['foundation_modules']} constructive modules without Mathlib/Lake; all {counts['foundation_declarations']:,} declarations ({counts['foundation_theorems']:,} theorems) have empty axiom sets.")
   replace_once('Other full geometric formulas, the full internal logical calculus and remaining native arithmetic remain open.',
    'The complete companion unique-existence problem is now encoded and checked generically, interpreted over actual scalar sections, and retained with all source sections and valuation registers through the same packet history. The rest of the full Specification, other geometric claims, the full internal logical calculus and remaining native arithmetic remain open.')
  text=prefix+'## Historical 130-source native-geometry checkpoint'+historical
  out[R/rel]=text.rstrip()+note
 return out
