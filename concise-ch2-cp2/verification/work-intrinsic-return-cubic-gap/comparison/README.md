# Testing uniqueness with the ordinary real field

This optional test imports the independent proof and Mathlib. None of the ten independent modules imports this test.

[The example](CompareReal.lean#L61) uses Mathlib's real square roots and real powers. The ground field is the ordinary real field with trivial adjoint. The point geometry in this example uses the project's complexification of that field. The return law follows from the field laws and the existence of square roots up to sign. The cube root of two serves only to distinguish the two solutions.

[no_single_orbit](CompareReal.lean#L78) refutes the assertion that all solutions of `rf_solution` can be matched by a relation total in both directions carrying the two signed tables. [no_single_fixed_line](CompareReal.lean#L88) refutes the equivalent assertion about the additive incidence lines of self-adjoint scalars. The example actually prevents matching either signed table separately.

The [Lean log](check.log) records `propext`, `Classical.choice` and `Quot.sound` for the unconditional examples and both negations. The generic separation theorem `cb_distinct` has an empty axiom list and explicit field premises.

From the parent directory, with the local Lean toolchain, compiled predecessors and Mathlib installed, run

~~~sh
sh comparison/rebuild.sh
~~~

This rebuilds the ten local modules and then the comparison. For the comparison alone after that build, run `sh comparison/check.sh`.
