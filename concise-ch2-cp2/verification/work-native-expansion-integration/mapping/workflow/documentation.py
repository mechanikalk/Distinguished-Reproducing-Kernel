"""Record complete finite-expansion members and the separate external assembly."""
from common import R,B,DOCS,need

def changes(c):
 out={};counts=c['counts'];stages=c['application']['stages'];links=c['contract']['expected_current_links']
 note=f"""

## Native finite expansions and external Specification assembly

The current checked development contains {counts['source_files']} Lean sources,
{counts['public_theorems']:,} public theorem reports and {counts['owned_declarations']:,}
module-owned declarations ({counts['owned_theorems']:,} theorems). All {stages}
historical drafts have audited integrated successors; {links} integration manifests
link to the fresh main audit. Source coverage remains 35 complete named
assertions, 136 proved components and three separately checked corrections.
All 695 source-record statuses remain unchanged. This integration adds no newly
mapped whole manuscript assertion.

The complete finite-expansion clause now has generic checked proofs, exact
scalar and native-section meanings, and reproductive membership. Its meaning
quantifies every indexed source section and every finite presentation of that
section. The finite list may have arbitrary length and arbitrary complex rows,
including the empty list. The theorem relates the whole transported section
sum to the pullback section, rather than selecting a particular presentation
or reading only one point. A singleton expansion recovers the underlying
kernel identity; the converse holds for every finite presentation.

The generic finite-sum checker applies checked equality proofs row by row.
Its scope check keeps bound variables out of ambient parameters, guards and
premises. Complete problem/proof numeral decoders retain all six problem
fields and the finite binders, reject malformed or trailing payloads, and have
unconditional roundtrip and injectivity proofs. Native rows consist of actual
scalar sections; the interpreted conclusion equates entire section sums.
Both code sections, every original source section and all valuation registers
persist through the same execution datum and exact history.

A separately labelled external assembly now derives a unique full reproductive
Specification output from arbitrary accepted companion and expansion proofs
for an admitted source. It uses one companion, one matrix and one output across
all clauses. Its uniqueness proof uses the checked companion statement. This
is an external Lean assembly of accepted clauses; the whole Specification is
not yet a single numerically encoded, checked and reproductive proposition.
The separate typed joint-sentence experiments are not integrated here.

The audit has {counts['selected_route_records']:,} selected report locations.
The {counts['native_finite_expansion_routes'] + counts['native_finite_expansion_diagnostics']}
distinct new roots comprise {counts['native_finite_expansion_routes']} ordinary
routes and {counts['native_finite_expansion_diagnostics']} context diagnostics;
the ordinary routes are also checked in the construction audit. The
{counts['native_finite_expansion_all_owned_routes']} new per-declaration policy
gates are counted separately. The external assembly's eight declarations and
seven selected routes are labelled explicitly. Exact inherited scalar,
section-definition, finite-presentation existence and admission/history support
remain recorded. Pure generic acceptance and semantic soundness routes exclude
fixed target certificates and old substantive transport or Specification
conclusions. Actual member/source wrappers retain their exact inherited datum
basis paths, including pullback_section; no blanket independence is claimed
for those wrappers. Nine inherited admission/history endpoints retain exactly
their predecessor support sets.

The four new core/codec modules have empty builtin and independently memoized
axiom sets. The fresh isolated foundation audit covers
{counts['foundation_modules']} modules and {counts['foundation_declarations']:,}
declarations ({counts['foundation_theorems']:,} theorems), all with empty axiom
sets inside the trusted Lean kernel. The full geometry still retains its
measured scalar, section, logical and library dependencies.

All 5,926 previously owned declarations retain their raw compiled statements,
bodies, ownership and axiom sets. All 1,032 previous selected route records,
327 defining-clause owner gates and 409 kernel-return owner gates, including
the two shared old equations, remain exact. Only the umbrella import list
changes among old sources. Historical proof packages and claims are preserved.
The raw 1,830-file original snapshot is reported literally, including metadata
drift; all 1,823 nonmetadata originals and all 461 copied Drk files are rechecked.
This work did not edit the original development or any expected snapshot hash.

The remaining internalization target is one checked native Specification with
shared companion/output and all clauses. Input kernel, unit-phase and
unit-direction admission foundations, primitive-realization coverage,
selection and uniqueness, and scalar/logical/section foundations remain open.
The present results do not derive all mathematics or Lean's checking rules
from the datum.
"""
 old_heading='## Native whole-kernel return propositions';new_heading='## Native finite expansions and external Specification assembly'
 for rel in DOCS:
  text=(B/rel).read_text();need(new_heading not in text,'Documentation already finalized')
  need(text.count(old_heading)==1,'Missing unique prior155 summary')
  prefix,historical=text.split(old_heading,1)
  historical=historical.replace('The current checked development contains 155 Lean sources,','At the preserved 155-source checkpoint, the checked development contained 155 Lean sources,',1)
  def replace_once(before,after):
   nonlocal prefix
   need(prefix.count(before)==1,'Missing unique current prose: '+before);prefix=prefix.replace(before,after)
  if rel=='README.md':
   for before,after in [('3,673 public-namespace',f"{counts['public_theorems']:,} public-namespace"),('5,926 declarations',f"{counts['owned_declarations']:,} declarations"),('4,014 theorems',f"{counts['owned_theorems']:,} theorems")]:replace_once(before,after)
   replace_once('owned by the 24 core modules',f"owned by the {counts['foundation_modules']} core modules")
   replace_once('`make foundation` independently checks 1,407\ndeclarations in 24 constructive modules, including 471 theorems;',f"`make foundation` independently checks {counts['foundation_declarations']:,}\ndeclarations in {counts['foundation_modules']} constructive modules, including {counts['foundation_theorems']:,} theorems;")
   replace_once('All 122 certificate-route and 428 construction-route',f"All {counts['certificate_routes']} certificate-route and {counts['construction_routes']} construction-route")
   replace_once('Its 5,897-module compiled import inventory',f"Its {c['report']['import_report']['module_count']:,}-module compiled import inventory")
   replace_once('The 141 historical drafts with integrated successors under `staging/`',f"The {stages} historical drafts with integrated successors under `staging/`")
  if rel=='docs/concise-obligations.md':
   replace_once('The all-index/all-finite-expansion clause and a single full Specification with shared companion/output remain open; input admission and scalar foundations remain explicit.',
    'The complete all-index/all-finite-expansion clause is now also generically checked, exactly interpreted over arbitrary finite lists of actual scalar sections and reproduced as a member. A separately labelled external assembly proves unique full Specification output from accepted companion and expansion clauses with one shared companion/output. One jointly encoded and checked Specification member remains open; input admission and scalar foundations remain explicit.')
   replace_once('The fresh isolated foundation audit covers 24 constructive modules without Mathlib/Lake; all 1,407 declarations (471 theorems) have empty axiom sets.',
    f"The fresh isolated foundation audit covers {counts['foundation_modules']} constructive modules without Mathlib/Lake; all {counts['foundation_declarations']:,} declarations ({counts['foundation_theorems']:,} theorems) have empty axiom sets.")
   replace_once('The full arbitrary-expansion Specification, other geometric claims, the full internal logical calculus and remaining native arithmetic remain open.',
    'The arbitrary finite-expansion clause now has exact native scalar-section interpretation and reproductive membership, preserving every indexed source and every finite presentation. A separate external assembly supplies unique full Specification output from accepted clauses. One jointly encoded Specification member, other geometric claims, the full internal logical calculus and remaining native arithmetic remain open.')
  out[R/rel]=(prefix+'## Historical 155-source whole-kernel return checkpoint'+historical).rstrip()+note
 return out
