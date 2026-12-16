# Returning the generated part by internal constructions

The entry point is [ix_return](ReturnIntersectionOriginal.lean#L133). Its only premise is the existing standalone `Concise.ContactInput.datum Q`. It supplies a subset of the original labels with the standalone datum, both restricted signed tables, both link readings and the full `idc_inside` property. The same statement on the marked compact chart is [ix_datum](ReturnIntersectionDatum.lean#L118) with the literal predicate `idc_core` introduced in the predecessor. The proof does not ask for an auxiliary reference solution or for exhaustiveness of the original model.

* Universal closure induction gives [adjoints and coordinates](ReturnIntersectionAxis.lean) and both [kernels, quadrance and spread](ReturnIntersectionOutput.lean).
* [Normalization and the conjugate quarter-turn](ReturnIntersectionBasis.lean) produce a generated orthonormal pair. [The resulting change of axes](ReturnIntersectionMotion.lean) preserves the generated part in both directions.
* [Pencil tests and common neighbours](ReturnIntersectionRead.lean) can be witnessed internally. This is what justifies moving quantifiers to the smaller domain.
* [The restricted slides, dilations and rotations](ReturnIntersectionSpine.lean) give the full spine. [The arithmetic operations, Start and the return law](ReturnIntersectionDatum.lean) follow on this same subtype.
* [The signed solution and idempotence](ReturnIntersectionSolution.lean) are proved at the inherited marks. [Transfer and pullback](ReturnIntersectionOriginal.lean) recover the statement on the original labels in either polarity.

The result concerns the least closed part. Closure under making a grid point from its coordinates does not itself supply the reverse implication for an arbitrary predicate. The construction makes no claim that all models are generated, that the generated part is proper, or that it has any prescribed obstruction to a finite pattern.

Run `sh check.sh` in this directory with the compiled predecessor available. The nine modules have 54 named theorems and two definitions. Each has a printed axiom report. The separate diagnostic traverses the transitive constant dependencies and checks for excluded model code and comparison lemmas. This local check uses the predecessor's compiled modules and does not perform an empty-environment replay.
