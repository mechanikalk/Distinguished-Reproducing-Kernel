"""Bounded current-count updates and explicit historical/current proof scope."""
import re
from common import R,B,DOCS,need

def changes(c):
 out={};counts=c['counts'];stages=c['application']['stages']
 note=f"""

## Lower validity and pairing recovery from kernel data

The current checked development contains {counts['source_files']} Lean sources,
{counts['public_theorems']:,} public theorem reports and {counts['owned_declarations']:,}
module-owned declarations ({counts['owned_theorems']:,} theorems). All {stages}
historical drafts have audited integrated successors; 41 integration manifests
link to the fresh main audit. Source coverage remains 35 complete named
assertions, 136 proved components and three separately checked corrections;
all 695 source-record statuses are preserved.

The incidence-validity bridge now has an eleven-declaration lower base and a
five-declaration reciprocal/division facade. Ten public names retain their
statements while changing module ownership. One private helper is renamed and
re-elaborated; its proof body is explicitly not claimed to be identical. Its
generic caller changes the helper reference. Six public arithmetic/carried
proof bodies now use the existing checked coefficient certificates. Compiled
preservation covers 2,367 declarations in the 58 affected module names, with
these stated exceptions. The two preserved power-data interfaces
`checked_pointPower` and `power_member_data` now avoid the six old recipe-validity
suppliers in their complete type/body dependency paths. Fixed coefficient
certificates and the existing scalar and Number foundations remain.

For either face, an arbitrary complex sesquilinear form compatible with the
cubic kernel on the physical ball is exactly `c • signedForm`, where `c^3 = 1`.
Hermitian symmetry is derived for the anchor-normalized representative, which
is uniquely the signed form. Raw pairings retain the scalar phase ambiguity.
The proof uses the nonzero local cubic branch near the anchor and opposite
small affine scales; it does not assume Hermitian symmetry of the raw form or
use projector, quadrance or spread formulas to recover that form.

Actual projectors and retained/discarded norm ratios are independent of this
phase, giving the existing quadrance and spread readouts. Projection uniqueness
keeps the nonnull-pole premise. Totalized ratio equalities do not remove the
nonnull domains needed for geometric normalization. The noncompact kernel
premise is restricted to the actual physical ball; the same ball subset is
sufficient on the compact face.

Accepted cubic coefficient proofs and bare solution members supply these
external geometric consequences through the existing interpretation. This is
not a new internal encoding or solution-membership proof of every geometric
proposition, nor a proof of unrestricted completeness or primitive fixed-point
uniqueness. The compact arbitrary-history bridge has its separately reported
inherited kernel-section supplier; it is not included in the core supplier-absence
claim. Complex scalars, modules, sesquilinearity, chart/ball/kernel semantics,
exponentiation, real topology, Mathlib and the measured Lean axioms remain.

Original proof packages and the sixteen-owner predecessor remain frozen
historical evidence. The original 1,830-file snapshot is reported literally,
including metadata drift, with all 1,823 nonmetadata originals and all 461
copied Drk files independently rechecked. This work did not edit the original
development or any expected snapshot hash.
"""
 old_heading='## Incidence validity from checked coefficients'
 new_heading='## Lower validity and pairing recovery from kernel data'
 for rel in DOCS:
  text=(B/rel).read_text();need(new_heading not in text,'Documentation already finalized')
  need(text.count(old_heading)==1,'Missing unique prior112 checkpoint section')
  prefix,historical=text.split(old_heading,1)
  # These phrases describe the current staging registry; the explicit112
  # historical section below retains its original95-stage/40-link numbers.
  prefix=re.sub(r'\b95(?= historical(?: |\n))',str(stages),prefix)
  historical=historical.replace('The current checked development contains 112 Lean sources,',
   'At the preserved 112-source checkpoint, the checked development contained 112 Lean sources,',1)
  historical=historical.replace('Two unchanged power-data interfaces, `checked_pointPower` and `power_member_data`,\nstill reach',
   'At that checkpoint, the two power-data interfaces `checked_pointPower` and `power_member_data`\nstill reached',1)
  if rel=='README.md':
   for before,after in [('2,862 public-namespace',f"{counts['public_theorems']:,} public-namespace"),('4,270 declarations',f"{counts['owned_declarations']:,} declarations"),('3,069 theorems',f"{counts['owned_theorems']:,} theorems")]:
    need(prefix.count(before)==1,'Missing current README count: '+before);prefix=prefix.replace(before,after)
  text=prefix+'## Historical 112-source incidence-validity checkpoint'+historical
  out[R/rel]=text.rstrip()+note
 return out
