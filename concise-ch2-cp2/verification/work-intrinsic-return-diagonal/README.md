# A single unit across evaluations

[Geometric condition](ReturnDiagonalBase.lean#L37) · [Measurement test](ReturnDiagonalHistory.lean#L53) · [Successive evaluations](ReturnDiagonalRun.lean#L43) · [Two models](ReturnDiagonalModels.lean#L36)

## What exact evaluation preserves

Let \(\Sigma\) be a state of relationships on a type of point names. Write \(Q\) for its incidence relation and \(K\) for its full evaluated table. The notation \(K(x,y,z)\) says the comparison of \(x\) with \(y\) has label \(z\). Labels can themselves be compared. In two evaluated geometries, let \(D\) relate point names from one to the other on that type. Assume it covers both sets of names and preserves and reflects incidence. The marks \(e,e'\) are the respective units. Lean proves

\[
 \left[\forall x,y,z,u,v,w,\quad D(x,u)\land D(y,v)\land D(z,w)\implies\big(
        K(x,y,z)\;\longleftrightarrow\;L(u,v,w)\big)\right]
 \quad\longleftrightarrow\quad D(e,e').
\]

The quantifiers on the left mean that all three related pairs can vary independently. The third pair is essential when a label is itself used as input. This statement concerns the specified evaluations of the project. An arbitrary ternary table need not be determined by its incidence and one label.

The calibration has an observable meaning.

* For every \(x\), the only compact spread label of \((x,x)\) is \(e\).
* For any \(x,y\) with \(Q(x,y)\), the only compact quadrance label of \((x,y)\) is \(e\).

[Both identities](ReturnDiagonalUnit.lean#L36) use the convention for spread in this development. In particular, it is the normalized overlap, complementary to quadrance. The diagonal reading is one. After incidence is matched, transporting one diagonal spread to its counterpart suffices. A single incident quadrance works too. The [proof from Start](ReturnDiagonalEvaluate.lean#L66) needs no prior square-root return. Coherent transport includes both signed kernels, their quadrances, spreads and domains, and the recovered operations. This fixes a unit label relative to the evaluations. No external unit of physical length is inferred.

For tables on the same points and unchanged incidence, take \(D\) to be equality. A pair of admissible evaluations then agrees in every cell exactly when the two units coincide. This does not claim that incidence alone selects just one possible marked point.

## The formal datum and the role of repetition

On separated names the [new characterization](ReturnDiagonalBase.lean#L53) uses a binary relation \(Q\) and two marks \(e,o\). It proves

\[
\begin{aligned}
 \mathrm{dg\_base}(Q,e,o)
 &\;\longleftrightarrow\;\exists f,\;\mathrm{Start}(Q,e,f,o)\\
 &\;\longleftrightarrow\;\mathrm{Origin}_Q(o)\ \land\
 \exists K,\ Q\equiv\mathrm{Links}(K)\ \land\
     \mathrm{WholeComparison}(K)\ \land\ \mathrm{dg\_uniform}(K,e).
\end{aligned}
\]

Here \(\mathrm{dg\_base}\) asks for the geometric base with thin rows, return of the reference direction after two quiet comparisons, and a **single** motion for each nonzero radial target that works across all paired frames. Thinness excludes provably distinct names with identical outgoing rows. See the [expanded definitions](diagonal-inputs.md). This is a relational description of the existing geometry. Its geometric clauses are substantive. The single-unit result does not derive those clauses from a bare fixed-point equation.

The original predicate remains \(\mathrm{ir\_datum}(Q)=\exists e,o,\;\mathrm{ir\_base}(Q,e,o)\land\mathrm{sc\_cycle}(Q,e,o)\). At the **same marks**, [the distinction](ReturnDiagonalBase.lean#L72) is exact.

\[
 \mathrm{Thin}(Q)\land\mathrm{ir\_base}(Q,e,o)\land\mathrm{sc\_cycle}(Q,e,o)
 \quad\longleftrightarrow\quad
 \mathrm{dg\_base}(Q,e,o)\land\mathrm{sc\_repeat}(Q,e,o).
\]

For each nonzero radial target \(a\) the single-motion requirement reads, in functional notation up to row equality, \(U(a)\sim M_a(U(e))\) for every paired frame \(U\). The older repetition test requires \(U(a)\sim N_a(N_a(U(e)))\) in every frame. A single \(N_a\) must work across all the frames for that target. Two quiet comparisons already returning the direction do not compel that extra factorization.

## Testing the distinction

[Every finite run](ReturnDiagonalHistory.lean#L38) begins with the original table and can extend by any full reply. The proof supplies a next reply at every stage. For each finite nonempty batch of observations this next reply preserves old triples and gives a fresh diagonal observation. The same \(e\) is read at every stage. The [uniqueness proof](ReturnDiagonalRun.lean#L68) needs only the initial diagonal to exclude any other value.

The [positive example](ReturnDiagonalModels.lean#L36) satisfies both requirements. The [second example](ReturnDiagonalModels.lean#L49) has both signed tables, the ordered products, exact agreement and progress for every finite run, and a unique measured unit throughout. It fails the old sentence for every pair of marks. Thus treating exact reproduction as calibration leaves the extra motion factorization to be derived from other features of the datum, if possible. Selection of the complete analytic complex model remains open.

[Finite-depth recording](ReturnDiagonalRecord.lean#L43) includes the measured unit, preservation, reconstruction, and the recording rule. Recording requires proofs of the statements it records. It does not establish the soundness of Lean from within this system.

## A separate test of the stronger condition

This part addresses the inverse problem. It is independent of the definition of a consistent unit. For mutual column labels \(d=K(x,e)=K(e,x)\), take candidate reverse labels \(s=K(a,h),\ t=K(h,a)\), and write \(j=\langle s,t\rangle\) for the recovered pairing. A [bounded match](ReturnDiagonalCheck.lean#L39) means
\[
 K(s,t)=K(d,e),\qquad N(j)\preceq N(d)+B.
\]
Here \(N(z)=\langle z,z\rangle\), \(B\) is a single represented squared magnitude for all the tests, and \(v\preceq w\) means the difference is a represented squared magnitude. The comparisons are relations in Lean. Witnesses may depend on the input. There is no requirement that a diagonal input have a diagonal witness.

[Lean proves](ReturnDiagonalBudget.lean#L85) that on a returning chart the existence of any such bound is equivalent to the previous cell condition. If a bound exists, zero works. The proof uses the following steps.

1. A match with \(j\ne d\) is a cubic ambiguity. The [surplus identity](ReturnDiagonalSurplus.lean#L55) gives \(N(j)=d^2+3(1+d)\) on the self-adjoint inputs. Thus \(d\preceq B\) for such a match.
2. If both \(d\) and \(-d\) admit only incorrect matches, the product of the two gaps gives [\(d^2\preceq B^2\)](ReturnDiagonalBound.lean#L39). [Scaling by a sixth power](ReturnDiagonalLarge.lean#L38) contradicts this for a suitable scale on any nonzero fixed input.
3. The [pole](ReturnDiagonalCheck.lean#L72) supplies a square root of minus one. The [cancellation proof](ReturnDiagonalScale.lean#L65) removes the sign and the scaling. The reverse implication uses the recovered square roots and exact matches.

No total order or Archimedean assumption is used. Neither the bounded-match property nor bare existence of reverse matches is taken as an axiom of calibration. Whether the matches without a bound suffice remains open here.

## Verification

[New declarations](diagonal-inventory.md) · [Kernel input](diagonal-input.txt) · [Replay](diagonal-replay.log) · [Dependency audit](diagonal-audit.json) · [Parent archive](ReturnLanguage.zip)

All 30 new theorems and five definitions across 14 modules report empty axiom lists. The general results reach 5,602 declarations including 4,279 theorems. The checker traces the measurement equivalences, successive evaluations and representation separately. None of those three proof closures uses the two-step condition, the older cell condition or the bounded-match test. The combined audit includes the two models and the inverse comparison.

Two fresh Lean 4.29.1 runs, including a clean source copy on the same installation, produced identical proof inputs, logs and audit reports. Each run submitted 7,529 declarations including 5,663 proofs, generated 90 recursors and checked 7,619 declarations in an empty kernel environment at trust level zero. The audit rejected a corrupted proof and verified the recording checks for the submitted proofs. The intrinsic closure contains no Mathlib, Drk, opaque declarations, quotient primitives, placeholders, `propext`, `Classical.choice` or `Quot.sound`. This is a check inside Lean's type theory.

Run the portable offline checks in this directory.

```sh
python3 -B check_diagonal.py
```

A fresh kernel replay also needs the installed Lean toolchain and compiled parent paths in [lean_path.txt](lean_path.txt).

```sh
ulimit -s 65520
python3 -B replay_diagonal.py
```

The [historical ledger](diagonal-history.json) remains at 4,908 of 7,343 statements. The 2,435 open items include 2,271 with dependencies in their types, 153 filtered helpers, nine open repairs and two search statements. Historical checks are separate from the intrinsic closure and use selected Mathlib and Drk declarations.

* [Legacy signatures](legacy/README.md) reduces the joint test on 172 signatures and verifies 38 new declarations. Its conditions still include logical and helper obligations.
* [Signature survey](types/README.md) checks direct reflexivity at all 211 historical `.eq_1` signatures. Their types retain dependencies. The survey found four helper signatures covering 2,263 of the 2,271 open types when theorem bodies are omitted. No new unconditional credit is assigned for these checks.
