# Checked formulas in a native signed history

Import `NativeSignedMembershipJoint`. All results below are in
`Concise.NativeSignedMembership`. Each of the four modules passed strict
build attempt `0001`.

## What the solution carries

The state index `SixIndex I` is `(I ⊕ Five × Bool) ⊕ Nat`. The first summand
retains every original section and gives each of the five scalar certificates
two new cells. The natural-number summand stores the original joint formula and
proof at 0 and 1, followed by an arbitrary sequence of scalar registers. A cell
of value `a` is the finite row `[(a,origin)]`. Evaluation at the origin returns
`a`, and natural numerals embed injectively. The native return fixes the
origin. Consequently each new cell stays fixed as the source sections move.

| Result | Scope |
| --- | --- |
| `member_iff` | For any proof numeral and formula, membership in a generated admitted packet is equivalent to the signed specification and positive-checker acceptance. |
| `member_history` | Each step retains both checked headers and the scalar registers. Projecting out the added cells gives exactly the original moving state. |
| `five_members`, `five_history` | All five earlier positive-checker pairs work separately and simultaneously. |
| `joint_stored_iff` | The original joint formula and an arbitrary proof numeral use the original finite combined checker. |
| `six_exist` | On either sign and for every original index type, one input stores all six pairs at every step of the selected family. |
| `carries_six_iff`, `unique_family_carrying_six` | Every specified family on the enlarged index carries all six for every source and register sequence. The signed family is unique. |
| `six_laws` | Decoding gives anisotropy, nonzero two, additive halving commuting with the phase-one companion, both inverse laws for nonzero scalars, inverse uniqueness and the full generated-admitted joint sentence for every index type. |

The first five proof numerals are exactly those of `NativePositiveCodecs`
and `NativeInverseCodes` used in the prior positive execution membership.
The inverse proofs use their positive-checker encodings. The sixth is exactly
`NativeJointSpecificationCode.proofCode`. The checker decodes each proof tree.
No rule selects an axiom by the name of a target.

## Boundary

The construction extends the index set of the actual native family. It does
not claim that arbitrary pre-existing inputs already contain these cells.
The semantics are those of the constructed completed scalar carrier with
its previously proved rule soundness. The result concerns generated admitted
inputs and preserves both hypotheses. It is independent of the old complex
execution API and makes no identification of the two state types. The proof
does not establish primitive carrier selection, infer all scalar laws solely
from code storage, or remove Lean's foundational dependencies.
