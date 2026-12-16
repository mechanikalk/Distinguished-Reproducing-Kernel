"""Refresh current figures and record the precise whole-kernel member boundary."""
from common import R,B,DOCS,need

def changes(c):
 out={};counts=c['counts'];stages=c['application']['stages'];links=c['contract']['expected_current_links']
 note=f"""

## Native whole-kernel return propositions

The current checked development contains {counts['source_files']} Lean sources,
{counts['public_theorems']:,} public theorem reports and {counts['owned_declarations']:,}
module-owned declarations ({counts['owned_theorems']:,} theorems). All {stages}
historical drafts have audited integrated successors; {links} integration manifests
link to the fresh main audit. Source coverage remains 35 complete named
assertions, 136 proved components and three separately checked corrections.
All 695 source-record statuses remain unchanged. These native problem schemas
add no newly mapped whole manuscript assertion. The audit contains
{counts['selected_route_records']:,} selected route records: the
{counts['native_kernel_return_routes'] + counts['native_kernel_return_diagnostics']}
distinct new selected roots comprise {counts['native_kernel_return_routes']}
ordinary routes and {counts['native_kernel_return_diagnostics']} context diagnostics;
the ordinary routes also appear in the construction audit. The
{counts['native_kernel_return_all_owned_routes']} per-declaration policy gates,
including {counts['native_kernel_return_shared_owned_routes']} shared old equations,
are accounted for separately rather than counted as additional selected roots.

Two complete conditional kernel-return problems now have encoded generic
proofs, exact scalar and native-section meanings, and reproductive membership.
The first states equality of the entire signed two-point degree-three kernel
under an arbitrary unitary two-by-two matrix. The second states the same whole
kernel return for the actual carried tangent generator, including its trace
term, from unit-direction and unit-phase premises. Both compact and noncompact
faces are covered. The inverse is the existing total complex inverse, including
its value at zero; this does not assert analytic continuation through poles.

The generic equality calculus checks explicit premise lookup, guarded ideal
consequences, reflexivity, symmetry, transitivity and operation congruence.
Its problem syntax records parameters, guards, all equality premises and the
conclusion. Complete problem/proof numeral decoders reject malformed or trailing
payloads, with unconditional exact encode/decode and injectivity laws. No
acceptance proxy, theorem-name opcode or assumed target-truth field is used.
The six new core/codec modules have empty builtin and independently memoized
axiom sets. The fresh isolated foundation audit now covers
{counts['foundation_modules']} modules and {counts['foundation_declarations']:,}
declarations ({counts['foundation_theorems']:,} theorems), all with empty axiom
sets inside the trusted Lean kernel.

The existing execution datum carries both numeral sections, every original
source section and arbitrary complex valuation registers. Native quantifiers
range over actual scalar sections. Generic accepted-code soundness derives the
encoded proposition without a fixed target certificate. Dedicated construction
endpoints supply the explicit certificates. The source-frame endpoint extracts
kernel carriage and both unit conditions directly from the actual reproduction
witness before applying arbitrary-code soundness. Exact events, whole history
and the four-return cycle preserve the same packet.

Inherited scalar/basis support and source admission/history dependencies remain
explicit context diagnostics with exact TYPE/BODY paths. They are not claimed
absent from the carrier foundation. Arbitrary-code entailments exclude fixed
certificates and the old substantive frame, unitarity and kernel-return laws.
The earlier quadrance/spread and unique-companion members remain intact.

The implemented reproductive Specification already has an external definition
and external existence/unique-output proofs. Its remaining internalization
includes the clause for every indexed section and every finite expansion,
followed by one native Specification sharing the same companion and output
across all clauses. Input kernel, unit-phase and unit-direction foundations,
primitive-realization coverage/selection/uniqueness, and scalar/logical/section
foundations remain open. This does not derive all mathematics or Lean's own
checking rules from the datum.

All 5,519 previously owned declarations retain their compiled statements,
bodies, ownership and axiom sets; only the umbrella import list changes among
old sources. Historical proof packages and claims remain preserved. Unchanged prefix rules
add exactly two newly visible generated equations to 257 old exclusion fields;
all prior exclusions, required suppliers and dependency counts are preserved.
The exact 930 previous route records remain frozen as historical evidence. The raw
1,830-file original snapshot remains reported literally, including metadata
drift; all 1,823 nonmetadata originals and all 461 copied Drk files are rechecked.
This work did not edit the original development or any expected snapshot hash.
"""
 old_heading='## Native defining companion proposition';new_heading='## Native whole-kernel return propositions'
 for rel in DOCS:
  text=(B/rel).read_text();need(new_heading not in text,'Documentation already finalized')
  need(text.count(old_heading)==1,'Missing unique prior140 summary')
  prefix,historical=text.split(old_heading,1)
  historical=historical.replace('The current checked development contains 140 Lean sources,','At the preserved 140-source checkpoint, the checked development contained 140 Lean sources,',1)
  def replace_once(before,after):
   nonlocal prefix
   need(prefix.count(before)==1,'Missing unique current prose: '+before);prefix=prefix.replace(before,after)
  if rel=='README.md':
   for before,after in [('3,480 public-namespace',f"{counts['public_theorems']:,} public-namespace"),('5,519 declarations',f"{counts['owned_declarations']:,} declarations"),('3,790 theorems',f"{counts['owned_theorems']:,} theorems")]:replace_once(before,after)
   replace_once('owned by the 18 core modules',f"owned by the {counts['foundation_modules']} core modules")
   replace_once('`make foundation` independently checks 1,215\ndeclarations in 18 constructive modules, including 430 theorems;',f"`make foundation` independently checks {counts['foundation_declarations']:,}\ndeclarations in {counts['foundation_modules']} constructive modules, including {counts['foundation_theorems']:,} theorems;")
   replace_once('All 122 certificate-route and 393 construction-route',f"All {counts['certificate_routes']} certificate-route and {counts['construction_routes']} construction-route")
   replace_once('Its 5,882-module compiled import inventory',f"Its {c['report']['import_report']['module_count']:,}-module compiled import inventory")
   replace_once('The 126 historical drafts with integrated successors under `staging/`',f"The {stages} historical drafts with integrated successors under `staging/`")
  if rel=='docs/concise-obligations.md':
   replace_once('The remaining kernel, phase, direction and full section-expansion clauses, and other complete geometric claims, remain open.',
    'Two complete conditional whole-kernel return problems are also encoded and checked generically: arbitrary unitary-matrix preservation and actual carried-frame return from the two unit premises, for both signs. Their exact problem/proof codes have native scalar-section meaning and reproductive membership. The all-index/all-finite-expansion clause and a single full Specification with shared companion/output remain open; input admission and scalar foundations remain explicit.')
   replace_once('The fresh isolated foundation audit covers 18 constructive modules without Mathlib/Lake; all 1,215 declarations (430 theorems) have empty axiom sets.',
    f"The fresh isolated foundation audit covers {counts['foundation_modules']} constructive modules without Mathlib/Lake; all {counts['foundation_declarations']:,} declarations ({counts['foundation_theorems']:,} theorems) have empty axiom sets.")
   replace_once('The rest of the full Specification, other geometric claims, the full internal logical calculus and remaining native arithmetic remain open.',
    'Two complete whole-kernel problems now also belong to actual scalar-section packets with all original sections and valuation registers, exact reproduction and event history. The actual-frame endpoint extracts kernel and unit conditions directly from reproduction. The full arbitrary-expansion Specification, other geometric claims, the full internal logical calculus and remaining native arithmetic remain open.')
  out[R/rel]=(prefix+'## Historical 140-source defining-companion checkpoint'+historical).rstrip()+note
 return out
