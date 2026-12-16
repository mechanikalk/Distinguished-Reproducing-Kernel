"""Bounded current-count corrections and explicit concise-validity progress."""
import re
from common import R,B,DOCS,need

def changes(c):
 out={};counts=c['counts'];stages=c['application']['stages']
 note=f'''

## Incidence validity from checked coefficients

The current checked development contains {counts['source_files']} Lean sources,
{counts['public_theorems']:,} public theorem reports and {counts['owned_declarations']:,}
module-owned declarations ({counts['owned_theorems']:,} theorems). All {stages}
historical drafts have audited integrated successors; 40 integration manifests
link to the same fresh audit. Source coverage remains 35 complete named
assertions, 136 proved components and three separately checked corrections.

For the exact typed join/meet syntax, a nonzero final cross-product result
implies nonzero inputs recursively, including all atom leaves. The existing
checked output-coefficient formulas therefore prove full recursive construction
validity. The actual addition, negation, subtraction, multiplication, reciprocal,
division and finite-power consumer/member/history proofs use this bridge. Five
proof bodies in four existing modules changed; all 253 surviving declarations
in the eight affected modules retain their exact types, universes, kinds and
axiom sets, and the other 248 normalized bodies are preserved. One unused
generated proof helper was retired after checking that it had no incoming
compiled references.

Reciprocal remains projectively valid at zero. Raw projective division is valid
exactly when its two inputs are not simultaneously zero; the existing finite
division consumer still requires a nonzero denominator. No statement, packet
formula, certificate code or scalar domain was weakened. The per-node certificate
prototype remains separately preserved and is not imported.

Two unchanged power-data interfaces, `checked_pointPower` and `power_member_data`,
still reach the four older arithmetic-validity theorems through their type and
Number machinery. Their exact dependency paths remain recorded. Removing those
paths requires a lower-layer validity import split and replacement of the
underlying arithmetic suppliers; global removal is not claimed here.

Coefficient-formula solution membership supplies these geometric conclusions
through the existing complex interpretation. Geometric `Valid` is not itself
claimed as a newly encoded internal solution member. Scalar/module foundations,
Nat recursion, Mathlib and the measured standard three Lean axioms remain. The
original 1,830-file snapshot is still reported literally, with metadata drift
separated from strict verification of all 1,823 nonmetadata originals and all
461 copied Drk files. This work did not edit the original development or any
expected snapshot hash.
'''
 for rel in DOCS:
  text=(B/rel).read_text();need('## Incidence validity from checked coefficients' not in text,'Documentation already finalized')
  # These are existing current-count phrases, not unrelated source line numbers.
  text=re.sub(r'\b90(?= historical(?: |\n))',str(stages),text)
  if rel=='README.md':
   for before,after in [('2,848 public-namespace',f"{counts['public_theorems']:,} public-namespace"),('4,255 declarations',f"{counts['owned_declarations']:,} declarations"),('3,054 theorems',f"{counts['owned_theorems']:,} theorems")]:
    need(text.count(before)==1,'Missing current README count: '+before);text=text.replace(before,after)
  out[R/rel]=text.rstrip()+note
 return out
