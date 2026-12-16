# Native sections and the Gaussian Cauchy quotient

All work is in this separate copy. The prior positive-foundation checkpoint and
original project remain unchanged.

The noncompact finite section carrier is now constructed from actual native
kernel rows with ball centers, identifying rows with equal response on the ball.
Addition and scalar action descend with proved laws. The exact finite Gram form
descends to a unique Hermitian reproducing pairing. Its null space is proved to
be exactly the zero-response rows; the quotient is therefore positive definite.
Cauchy–Schwarz and evaluation bounds follow from the native kernel positivity.
No section module, inner product, nondegeneracy, or Cauchy–Schwarz law is supplied
as an assumption.

The actual companion and axis reflection preserve the ball and induce section
symmetries. The companion is anti-linear, conjugates the pairing, and returns
after four applications. Reflection is linear, preserves the pairing, and is
involutive. A point companion is different from multiplication by scalar `i`;
its induced section action is not asserted to square to minus the identity.

A second construction forms the quotient of Gaussian-rational Cauchy sequences
by vanishing squared-norm difference. Constant sequences embed faithfully.
Addition, multiplication, negation and conjugation preserve Cauchy sequences and
respect that equivalence. Their ring laws, integer casts and powers are proved.
Every nonzero class has a representative eventually bounded away from zero,
which supplies its reciprocal and both inverse laws. Null classes are explicitly
mapped to zero; a sequence tending to zero is not naively inverted term by term.
The Field instance is assembled from these proofs. Anisotropy is proved on this
quotient, rather than supplied as an extra scalar law.

Point addition, companion/quarter-turn and reflection are then constructed over
these scalar classes. Positive anisotropy, nontriviality and the native companion
predicate follow. The original Gaussian point geometry embeds faithfully and
preserves both literal CH²/CP² kernel formulas. This is not yet an identification
with the full original complex realization or proof that the primitive datum
forces this particular completion construction.

[NativeSectionCompletion.lean](NativeSectionCompletion.lean) is the combined
Mathlib/Drk-free entrypoint. Every new mathematical module has a strict recorded
build and a complete compiled-owner axiom inventory; independent reviews bind
the exact source and build evidence. Inventories include generated helpers, not
only independent mathematical claims. Only measured subsets of `propext`,
`Quot.sound` and `Classical.choice` are allowed. No custom axioms or `sorryAx` are
accepted. No whole-project rebuild or new full dependency-graph replay is claimed.

```sh
python3 verification/work-native-section-completion/check_entrypoint.py
```

This rechecks recorded pins and the entrypoint using cached imports. See
[checkpoint.json](checkpoint.json) for the exact verified cohort.

The name `CompletedScalar` denotes the constructed Cauchy quotient. A topology
and metric-completeness theorem for it have not yet been formalized. Infinite
section completion, global complex projective geometry, primitive carrier and
phase selection, primitive whole-datum uniqueness, and native proof-code
membership for all these new facts remain open. The existing original-complex
membership bridge still uses Mathlib. Lean foundations and initial arithmetic
remain, and no reduction to only non-null existence or axiom-free closure has
been established.
