# Remaining arithmetic and scalar proofs

[Main equivalence](Four.lean#L38) · [Cauchy tests](OrderTests.lean#L29) · [Weaker logical premises](Stable.lean#L35) · [Statement inventory](scalars-index.md)

**38 additional supporting obligations have checked proofs**, bringing the total to 253 of 470. Of the other 217, exactly 23 have types whose dependencies are now clear. At the ordinary type universe those 23 and the eight outstanding arithmetic statements with clear types reduce jointly to four of the 23. One of the eight also occurs among the 23.

This reduction is conditional. The four statements themselves remain open. No new historical theorem is credited, so the previous count stays at 63 of 386. The index records the exact names, including all conditional targets and the remaining historical dependencies.

## Four retained conditions

The [joint theorem](Four.lean#L38) uses the following original statements at the universe levels displayed there.

1. A relation-preserving unary map sends related inputs to equal quotient classes. At these levels this is equivalent to quotient soundness for arbitrary relations on ordinary types.
2. Membership in a list is literally the same proposition after a permutation.
3. Having no repeated entries is literally the same proposition after a permutation.
4. Strict comparison of rational Cauchy sequences gives literally equal propositions when either representative is replaced by an equivalent one.

[Conditions 1 and 4](Four.lean#L28) suffice for 19 more supporting statements and all eight arithmetic statements. Conditions 2 and 3 remain separately open and play no role in these deductions.

The first condition supplies binary compatibility and [dependent function extensionality](Simultaneous.lean#L20) by evaluating sections through the quotient by pointwise equality. This yields [the coercion and pointwise laws](Simultaneous.lean#L35) and [five laws on semilinear maps and equivalences](Simultaneous.lean#L65). The [permutation proofs](Permutations.lean) show that mapping, erasing and taking the union of lists respect permutation. The first condition then supplies the corresponding quotient equalities, including insertion at the head.

This verifies the equivalence for the indicated instances. The audited wrappers retain their full original universe binders. No minimality or unrestricted universe generalization of the joint theorem is claimed.

## Recovering the eight arithmetic statements

The [order argument](OrderTests.lean#L50) uses just condition 4 and the historical coercion proof. In fact, comparison with zero suffices for the readback direction. To test a class represented by a, compare zero with the square of the difference between a and the test sequence. A positive uniform gap on a tail gives a positive uniform lower bound on the square. The [fixed tolerance argument](OrderTests.lean#L29) then recovers equivalence from the absence of a positive squared gap. A well-defined zero comparison makes this a test on classes. Consequently equality in the stored quotient implies equivalence of representatives. This direction uses no quotient soundness premise.

The [alternative logical proof](Stable.lean#L65) reduces the earlier four instances of three logical schemes to three instances and proves the stronger conclusion that every class has an identifying test. The weaker sufficient conditions are ordinary function extensionality, the historical numeral equality, and a disjunction in Prop deciding equivalence of each pair of Cauchy sequences. No decision algorithm is required. Equality of the two constant Boolean functions on the lifted type of proofs of P encodes negation of P. Applying that construction twice permits literal equality of test outcomes, using the numeral law. [Double negation of Cauchy equivalence](Stable.lean#L8) can be removed constructively at each fixed tolerance. This avoids the former equality rule for functions with propositional domains.

## Verification

The additional proofs cover [semilinear maps](Semilinear.lean), [units, iterates and order](Ordered.lean), [integer powers](UnitGroup.lean), [natural bitwise recursion](Internal.lean), and [finite index enumeration](Enumeration.lean). 32 proof bodies are replaced. Six old proofs replay unchanged once their dependencies are repaired.

The fresh kernel environment contains 7,991 declarations, including 5,042 theorems. The [kernel report](scalars-audit.json) checks 33 conditional targets against the original expressions and universe parameters. Their open proofs are absent. One compiler-generated finite-index proof is expanded for this structural comparison. The [replay](scalars-replay.log) starts with zero imports and trust level zero, rejects axiom declarations and a deliberately invalid proof, and checks three forms of membership while retaining the original hypotheses. It uses primitive quotients and computational declarations drawn from the old workspace, including Mathlib and Drk.

Run the portable evidence check with the pinned archive at `../BinaryReturn.zip`.

```sh
python3 -B check_scalars.py
```

To reproduce the fresh replay with the historical compiled workspace and Lean 4.29.1, run

```sh
ulimit -s 65520
python3 -B replay_scalars.py
```
