"""Current-count updates and an explicit complete native geometric formula scope."""
import re
from common import R,B,DOCS,need

def changes(c):
 out={};counts=c['counts'];stages=c['application']['stages']
 note=f"""

## Native geometric formula membership

The current checked development contains {counts['source_files']} Lean sources,
{counts['public_theorems']:,} public theorem reports and {counts['owned_declarations']:,}
module-owned declarations ({counts['owned_theorems']:,} theorems). All {stages}
historical drafts have audited integrated successors; 42 integration manifests
link to the fresh main audit. Source coverage remains 35 complete named
assertions, 136 proved components and three separately checked corrections.
All 695 source-record statuses remain unchanged; this integration adds no
newly mapped whole manuscript assertion.

One full geometric formula is now internally encoded, checked, stored and
proved to reproduce: quadrance plus point-line spread equals one, with both
nonnull self-pairing guards and all six complex coordinate quantifiers. The
same formula schema covers both compact and noncompact signs. It contains
the actual signed pairing, conjugation, inverse, retained projection and
discarded vector expressions. The checker recomputes their guarded algebra;
its input contains complete syntax rather than a geometric theorem name or
an arithmetic sentence asserting checker acceptance.

Term, formula and proof numeral encodings have unconditional decode/encode
roundtrips and injectivity. Raw checking decodes both exact inputs before
checking the formula. The three Init-based core/codec modules have empty
builtin and independently memoized axiom sets, including their generated
declarations. The fresh isolated foundation audit now covers
{counts['foundation_modules']} modules and {counts['foundation_declarations']:,}
declarations ({counts['foundation_theorems']:,} theorems), all with empty axiom
sets. This is a dependency result inside the trusted Lean kernel.

The existing execution datum carries the actual formula and proof numeral
sections together with every original source section and every arbitrary
complex valuation register. Native quantifiers range over all actual scalar
sections, and equality compares the interpreted sections. On arbitrary states,
variable interpretation uses their scalar part; the prepared packet registers
and bound values are actual scalar sections. This does not identify arbitrary
non-scalar sections merely from their origin values. Acceptance supplies truth
through a uniform semantics proof; truth is not inserted as a packet data field.
The same admission, successor, events and four-return history retain the whole
packet. The corresponding geometric statement and carried comparison retain
the original nonnull domains. The separately reported carried packet output
and history routes retain the original kernel-section synthesis supplier as
part of their inherited state context. These diagnostics enforce its exact
presence and do not describe those context paths as supplier-free.

The inherited numeral language and earlier coefficient-certificate interfaces
remain intact. Full internal membership of other geometric claims, including
the complete kernel pairing classification, remains open. Complex scalars,
field/star/module structure, chart and kernel semantics, Mathlib and the
measured foundations of the interpretation remain. This checkpoint does not
prove unrestricted completeness, eliminate the scalar substrate, or prove
primitive fixed-point uniqueness. The finite-sample phase successor and
nondegeneracy experiments are not integrated here.

All 4,339 previously owned declarations retain their compiled statements,
bodies, ownership and axiom sets; no prior mathematical module source is
changed. Historical proof packages, stages and claims remain preserved. The
original 1,830-file snapshot is reported literally, including metadata drift;
all 1,823 nonmetadata originals and all 461 copied Drk files are independently
rechecked. This work did not edit the original development or any expected
snapshot hash.
"""
 old_heading='## Lower validity and pairing recovery from kernel data'
 new_heading='## Native geometric formula membership'
 for rel in DOCS:
  text=(B/rel).read_text();need(new_heading not in text,'Documentation already finalized')
  need(text.count(old_heading)==1,'Missing unique prior119 checkpoint section')
  prefix,historical=text.split(old_heading,1)
  prefix=re.sub(r'\b105(?= historical(?: |\n))',str(stages),prefix)
  historical=historical.replace('The current checked development contains 119 Lean sources,',
   'At the preserved 119-source checkpoint, the checked development contained 119 Lean sources,',1)
  if rel=='README.md':
   for before,after in [('2,925 public-namespace',f"{counts['public_theorems']:,} public-namespace"),('4,339 declarations',f"{counts['owned_declarations']:,} declarations"),('3,132 theorems',f"{counts['owned_theorems']:,} theorems")]:
    need(prefix.count(before)==1,'Missing current README count: '+before);prefix=prefix.replace(before,after)
  if rel=='docs/concise-obligations.md':
   before='General geometric syntax/semantics and certificates for the complete geometric target propositions remain open.'
   after=('A finite native geometric term/formula grammar, guarded checker and uniform scalar semantics now '
    'support one complete six-coordinate quantified quadrance/spread formula with both nonnull guards. '
    'Its exact proof/formula codes are carried by the existing execution datum, and arbitrary accepted '
    'code supplies truth and reproductive membership. Certificates for the remaining complete geometric '
    'claims and the full datum specification remain open.')
   need(prefix.count(before)==1,'Missing O05 current-scope sentence');prefix=prefix.replace(before,after)
   before='Eleven constructive modules now compile without Mathlib/Lake; all 549 declarations (186 theorems) have empty axiom sets.'
   after=(f"The fresh isolated foundation audit covers {counts['foundation_modules']} constructive modules "
    f"without Mathlib/Lake; all {counts['foundation_declarations']:,} declarations "
    f"({counts['foundation_theorems']:,} theorems) have empty axiom sets.")
   need(prefix.count(before)==1,'Missing O07 current foundation count');prefix=prefix.replace(before,after)
   before='Interpretation of the full internal logical calculus and remaining native arithmetic is open.'
   after=('The native geometric extension now stores and checks the full guarded six-coordinate '
    'quadrance/spread formula in actual scalar-section packets, with exact reproduction and history. '
    'Other full geometric formulas, the full internal logical calculus and remaining native arithmetic remain open.')
   need(prefix.count(before)==1,'Missing O10 current-scope sentence');prefix=prefix.replace(before,after)
  text=prefix+'## Historical 119-source kernel-pairing checkpoint'+historical
  out[R/rel]=text.rstrip()+note
 return out
