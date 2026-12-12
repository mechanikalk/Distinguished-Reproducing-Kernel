# Future integration boundary

This package is not imported by the current canonical umbrella and changes no
current membership/checker/completeness definition.

A possible cycle-free split is a `ConstructiveScope` module importing existing
`NativeQuantifiers` syntax, and a separate `ConstructiveScopeLegacy` module
importing it plus `TraceFormulaDerivations`. Preserve the original `ATerm` and
`NFormula` datatypes. The core must retain the local eager-case elaboration
setting and its all-module-owned empty-axiom audit; namespace/import changes
require a fresh generated-ownership census rather than assuming 35/68 persists.

New completeness interfaces may use `formulaClosed φ = true` and the own
`traceSupported φ = true` without mentioning inherited Finsets in their types.
The existing raw code checker/language can remain unchanged. The direct proof
should use own scope lemmas; deriving it merely by converting to the old
Finset completeness theorem would reintroduce the dependencies that this split
makes avoidable. Exact old statement compatibility remains available through
`formulaClosed_legacy` and `traceSupported_legacy` as an explicitly external
interface.

Constructive syntactic data does not resolve the semantic step that turns the
negative existential bounded expansion into positive truth of every arbitrary
row. That separately measured classical double-negation boundary still needs
its own treatment without restricting unbounded existential rows or replacing
the full original recognized fragment by a decidable subfragment. No theorem
here asserts this step constructive or irreducibly classical. Further free-
register substitution/congruence lemmas can be proved directly against list
membership as needed; this checkpoint establishes exact scope data and full
recognizer equivalence, not the complete replacement proof.
