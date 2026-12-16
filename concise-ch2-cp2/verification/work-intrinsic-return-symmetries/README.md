# Reversal, the compact dual and growth

[Operator test](ReturnOrbitOperators.lean#L45) · [Diagonal test](ReturnOrbitDiagonal.lean#L39) · [Global orientation](ReturnOrbitSignGlobal.lean#L72) · [Closed example](ReturnOrbitExample.lean#L36) · [Counterexample](ReturnOrbitEntry.lean#L38) · [Inventory](orbit-inventory.md)

## The adjoints depend on the form

Write \(h(x,y)=x_1y_1^\dagger+x_2y_2^\dagger\) on the recovered coordinates, and
\(H_\pm((t,x),(s,y))=ts^\dagger\pm h(x,y)\). For nonzero \(v\) the earlier sign calculation gives

| Generator | Positive \(H_+\), compact side | Indefinite \(H_-\), hyperbolic side |
|---|---|---|
| Hyperbolic boost \(B_v(t,x)=(h(x,v),tv)\) | Self-adjoint | Skew-adjoint |
| Compact rotation \(C_v(t,x)=(-h(x,v),tv)\) | Skew-adjoint | Self-adjoint |

Each generator is skew-adjoint for the form it preserves infinitesimally. The input here is the algebraic geometry of the returning chart. CH² and CP² name its intended complex realizations. The sign calculation alone works over real scalars too.

A stronger question is whether a single map \(d\) matches the two families in every ordered product
\[
 C_{d(v)}B_w=B_vC_{d(w)},\qquad C_{d(v)}C_{d(w)}=-B_vB_w .
\]
The existing product theorem forces \(d(v)=iv\) with \(i^\dagger=-i\) and \(i^2=-1\). The two orientations are \(i\) and \(-i\). The [new test at one point](ReturnOrbitOperators.lean#L45) characterizes exactly when such a map exists. It also gives the [skew-adjoint mixed product](ReturnOrbitOperators.lean#L65) \(C_{iv}B_v\) for both forms.

## What the test observes

Let \(Q\) be the binary incidence relation. A paired symmetry consists of two total, onto, direction-preserving relations \(M,N\) such that \(xQu\) agrees with \(yQv\) whenever \(xMy\) and \(uNv\). These can move the two arguments differently. They need not be functions on point names. [All seven definitions used by the observation law](orbit-inputs.md) are expanded separately.

A set \(S\) is [insensitive to reversal](ReturnOrbitObserve.lean#L36) if for every such pair and every \(x\)
\[
 (\exists y,\ xMy\land S(y))\quad\Longleftrightarrow\quad
 (\exists z,\ zMx\land S(z)).
\]
The [law](ReturnOrbitObserve.lean#L40) asks whether each such observation is constant on each motion orbit. It mentions no marks, fields, tables of values, operators, temperature or iteration counts. Testing sets of points is a higher-order quantification. No decision procedure for arbitrary sets is assumed.

* [Equal rows](ReturnOrbitObserve.lean#L52) give the same observation. The argument adds a single directed edge between the names to the identity relation. It uses no choice of row representatives.
* [The set of scalar squares](ReturnOrbitDetect.lean#L36) is insensitive to reversal. If the motion acts by multiplication by \(m\), two forward steps send \(w^2\) to \((mw)^2\). Thus the law at the unit forces scalar roots. Conversely, [one paired symmetry factors both halves](ReturnOrbitFactor.lean#L36) of any given paired symmetry through two applications, up to row equality.
* [The rule for extending a state](ReturnOrbitGrow.lean#L36) keeps observations shared by the old points of each represented orbit. New orbits are unrestricted. From a singleton unit \(e\), [adjoining one radial point](ReturnOrbitSingle.lean#L37) \(a\) satisfies this rule exactly when \(a\) is a scalar square. This includes zero. When \(eQa\), the incidence forces \(a=-1\). This is the operator test above.

The resulting [unmarked equivalences](ReturnOrbitGraph.lean#L39) separate base geometry from the additional restriction.

```lean
cl_datum K ↔ WholeComparison K ∧ ro_law (Links K)
sc_datum Q ↔ (∃ e f o, Start Q e f o) ∧ ro_law Q
```

These are proved equivalences between existing and new conditions. The second does not derive the base chart from an arbitrary graph. The first does not claim every whole comparison satisfies the law.

## Why the diagonal matters

For each output \(d=K(x,x)\), take the unit, the output, and **all** intermediate points \(t\) of a paired motion \(e\mapsto t\mapsto d\). Apply the same observation rule to this extension from the unit. The [diagonal test](ReturnOrbitDiagonal.lean#L39) uses only the compact table and its incidence.

1. The silent point has diagonal \(e\). Its intermediate points include the antipode. The test therefore [supplies the product identities](ReturnOrbitDiagonal.lean#L50).
2. Keeping the output \(d\) gives a first root \(t\). Keeping this intermediate point gives a second root \(u\), with \(u^2=t\) and \(t^2=d\). Since a diagonal is a norm, \(t\) is self-adjoint. The second root makes either \(t\) or its negative a norm. The [sign argument](ReturnOrbitHeat.lean#L36) produces the temperature response at ratio \(3/2\), with no choice of an order on all scalars.
3. Together these imply the [global observation law](ReturnOrbitDiagonal.lean#L81). Conversely, it allows every extension. On partner tables the test is [equivalent to the two-table return condition](ReturnOrbitDiagonal.lean#L89). The pointwise thermal converse in [ro_heat_point](ReturnOrbitHeat.lean#L53) explicitly uses fixed roots of norms. The global diagonal equivalence needs only the returning chart.

The [failure theorem](ReturnOrbitObstruction.lean#L38) shows exactly what can go wrong. In a [closed counterexample](ReturnOrbitEntry.lean#L38) expansion, retained comparisons, central orbit growth, ordered products and the exact decay threshold \(j<i\) hold simultaneously. Every diagonal individually passes the extension test. At \(d=K(e,e)\) there is a motion with
\[
 e\longmapsto t\longmapsto d,\qquad
 S(e),\quad \neg S(t),\quad S(d)
\]
for the observation of being a square. The \(3/2\) response at \(e\) fails. In this chart \(d=8\) in the recovered arithmetic, by the existing first-diagonal theorem. This refutes the implication from the specific growth and decay conditions in the counterexample. It leaves open stronger interpretations of exact reproduction.

## Orientation of a common motion

There are two distinct uses of symmetry here. The observation law uses paired motions of an incidence relation. The [simultaneous motion](ReturnOrbitSignRow.lean#L39) is one relation \(D\) acting on both entries of a cell. Every point has an image. Each of the two tables may initially match the cell in either order, independently for every cell.

The two readings determine a pairing up to adjunction. Its symmetrized value is independent of the order. The [residual of addition](ReturnOrbitSignImage.lean#L54) is orthogonal to the three images in the sum, hence to itself. This proves addition is preserved without surjectivity. Comparing sums along rows and columns [aligns opposite corners of any rectangle](ReturnOrbitSignRow.lean#L78). Consequently

* [two applications](ReturnOrbitSignScale.lean#L114) preserve the ordered pairing probes, even with no asymmetric cell assumed,
* [one asymmetric cell](ReturnOrbitSignGlobal.lean#L72) fixes a unique order for every cell in both tables, and
* [the same orientation](ReturnOrbitSignScale.lean#L125) controls the pairing and scalar multiplication, giving the ordinary or conjugated scalar action.

The operator identities already [supply an asymmetric cell](ReturnOrbitSignGlobal.lean#L44). Even the counterexample has [global orientation](ReturnOrbitObstruction.lean#L63) for every such motion. A unique orientation for each given motion does not give uniqueness of the model.

## Histories and proof recording

[One increasing sequence from the unit](ReturnOrbitHistory.lean#L38) satisfying observation preservation and covering the initial motion orbit is enough for the full datum on a returning chart. The implication uses no enumeration. For the construction in the opposite direction [ro_run](ReturnOrbitHistory.lean#L48) takes a countable presentation. A [closed example](ReturnOrbitExample.lean#L36) supplies it from the previously constructed countable model, gives strict growth with retained relationships, and eventually contains every finite batch. It starts from just the unit. It does not select a complete field.

[Recording the law and its recovery rules](ReturnOrbitHistory.lean#L61) works at every finite depth. Writing a proof into a record still requires a proof. Reading a record gives back its proposition. This result does not justify assuming a proposition in order to write its own proof.

## Verification and scope

* The [inventory](orbit-inventory.md) covers 70 theorems and seven definitions in 19 modules. All 77 have empty axiom lists. The [expanded observation law](orbit-inputs.md) reaches seven project definitions including five earlier ones. Those seven differ from the seven definitions newly added across the package.
* The [dependency report](orbit-audit.json) separates the 75 general results from the closed positive and negative examples. The general results reach 5,089 declarations including 3,844 proofs. The subreports check the orientation and two-iteration proofs in `readings` (2,901 declarations), elementary propagation in `weak` (68), and the diagonal equivalence in `chain` (4,236). The orientation argument does not invoke the global observation law or either return criterion.
* Two fresh intrinsic runs, including one from a clean source directory, produced byte-identical [input](orbit-input.txt), [kernel log](orbit-replay.log) and report. Each replay started in an empty environment at trust level zero and checked 6,901 submitted declarations including 5,137 proofs plus 90 generated recursors. Each rejected a corrupted proof and verified proof recording for all 5,137 submitted proofs. The intrinsic dependency closure contains no Mathlib, Drk, opaque declarations, quotient primitives, placeholders, `Classical.choice`, `propext` or `Quot.sound`. Lean's ambient type theory remains.
* The [logical comparison](legacy/README.md) reduces 163 historical statements at the specified universe levels to 21 of the previous 24 helpers plus double negation elimination. They imply dependent function extensionality for small types as well. Propositional extensionality suffices as an additional hypothesis for the stated converse using those two principles. The [type comparison](types/README.md) replays 19 original theorem signatures and removes choice from 17 proofs. All 19 still reach quotient soundness and propositional extensionality. These separate historical checks include selected Mathlib and Drk declarations.
* The [historical inventory](orbit-history.json) retains 4,908 of 7,343 statements. The remaining 2,435 consist of 2,271 open types, 153 filtered helpers, nine open repairs and two search statements. Neither conditional comparison earns unconditional credit.

Check the saved evidence, inventories and hashes offline after extraction with

```sh
python3 -B check_orbit.py
```

For fresh kernel checks on this installation run

```sh
ulimit -s 65520
python3 -B replay_orbit.py
python3 -B legacy/replay_legacy.py
python3 -B types/replay.py --replay
```

The [parent archive](ReturnNext.zip) is pinned by SHA-256. Fresh elaboration uses Lean 4.29.1 from [lean.sh](lean.sh) and external compiled objects at the paths in [lean_path.txt](lean_path.txt). The historical checks additionally use the compiled historical workspace. The offline checker uses only included files and Python's standard library.
