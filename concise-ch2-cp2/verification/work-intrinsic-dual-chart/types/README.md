# Inverses of Cauchy pairs and 35 conditional proofs

[Theorem index](types-index.md#conditional-kernel-replay) · [Lean input](types-input.txt) · [Audit](types-audit.json) · [Replay log](types-replay.log)

## What the inverse construction proves

[RawInverse.lean](RawInverse.lean) works directly with rational Cauchy sequences and their equivalence relation. For a pair \((a,b)\), an inverse is a pair \((c,d)\) satisfying

\[
ac-bd \approx 1,\qquad ad+bc \approx 0 .
\]

* `exactInverseGap` proves that an inverse exists if and only if the squared norm \(a_n^2+b_n^2\) has a positive rational lower bound on some tail. Given the bound, `inverseGap` constructs the pair by multiplying \((a,-b)\) by the Cauchy reciprocal of the squared norm. In reverse, the inverse coordinates are bounded. If both original coordinates were arbitrarily small late enough, the real part of their product could not approach one.
* `noRawInverse` proves that absence of an inverse is equivalent to both coordinates tending to zero. Nonvanishing alone therefore gives the double negation of inverse existence. The positive bound gives a witness.

These results use no axiom declarations in the isolated replay. They concern the historical rational Cauchy construction. They do not derive those sequences from the compact dual.

## What the historical comparison proves

The [index](types-index.md#conditional-kernel-replay) compares all 27 statements with only quotient soundness in the dependencies of their repaired types and all eight with no remaining type dependency on an axiom. This extends the preceding 21 comparisons by 14. The other 2,236 open types are outside this test.

| Axioms reached by the repaired historical proof | Statements |
|---|---:|
| `Quot.sound` only | 30 |
| `propext` only | 4 |
| Both | 1 |

The dependency counts describe these proofs. They give no lower bound on what other proofs could use.

[ProductsLift.lean](ProductsLift.lean) proves complex distributivity and three factorizations by calculating on representatives. The three parameter specializations and the affine tail identity use function extensionality. [Cyclic.lean](Cyclic.lean) uses the inverse result to prove the cyclic product is nonzero exactly when all three entries are nonzero. If a product vanishes and its second factor is nonzero, an inverse for the first factor would give a contradiction. The absence of an inverse suffices to show that the first factor vanishes. This avoids choosing an inverse or testing equality with zero.

[Equality.lean](Equality.lean) uses the earlier separation of constant Cauchy classes under `propext` to recover four nonvanishing statements. Under quotient soundness, `signBoundary` reduces nonvanishing of both sign choices to \(1\ne0\). The resulting sign proof uses both rules. No repaired proof in this group uses classical choice.

## What is counted

[Verification.lean](Verification.lean) checks the original theorem names, types and universes in a comparison environment with the two named axioms. The report lists the axioms reached separately for each proof. [Discharge.lean](Discharge.lean) turns those references into explicit proof arguments throughout the dependencies. Restoring the arguments must reconstruct the repaired declarations exactly. The separate replay of these conditional statements starts from a fresh environment at trust level zero and contains no axiom declarations. A deliberately corrupted proof must fail for each target.

The isolated replay checks 8,641 declarations including 5,361 theorems. The translation changes 127 declarations, including three opaque ones. The replay uses primitive quotients and selected historical definitions from Mathlib and Drk. The new inverse results and the conditional proofs carry no additional historical credit. All 35 original statements remain open for unconditional replay. The earlier 17 conversion tests and 20 specializations are retained and overlap with this count.

## Rechecking

Keep `../RadialGrowth.zip` alongside this directory. Run `python3 -B check_types.py` here for offline verification of the saved evidence. It checks the archive chain, source hashes, generated input, proof dependencies and inventory. For a fresh kernel replay use Lean 4.29.1 and the original compiled historical workspace.

```sh
ulimit -s 65520
python3 -B replay_types.py
```
