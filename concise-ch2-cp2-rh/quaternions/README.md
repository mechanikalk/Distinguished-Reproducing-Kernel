# Quaternions from two readings of the plane

[quat_return](QuatReturn.lean#L50) recovers an associative quaternion division algebra of operators over the fixed scalar rows. Every nonzero element has a unique two-sided inverse. Its center is exactly the fixed scalars. Within this algebra **all** square roots of the negative identity form the sphere $a^2+b^2+c^2=1$ over that center.

The [two research goals](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/blob/codex/abc/concise-ch2-cp2-rh/abc/GOALS.md) are independent. The coefficient field here is the fixed part of the recovered scalar axis. There is no assumed identification with an external continuum, no external quaternion type, and no assertion that the noncommuting operators act as scalars of the original contact relation.

## Why this family arises

The earlier [two turns](../EARLY.md#L25) suggested asking which operations can coexist with one reading of the diagonal. The earlier [quaternionic example](../EXACT-EXAMPLE.md) tests a different question, using quaternionic scalars in the starting geometry. Here the initial table is unchanged. Write $B$ for the recovered pairing, linear in its first slot, $\bar a$ for the adjoint on scalar rows, and $[x,y]$ for the recovered alternating area. Equality below is agreement of rows, called `SameRow` in Lean.

1. **What represents area?** For each $x$, ask for $Jx$ with $B(t,Jx)=[t,x]$ for every $t$. [The representation](QuatTurn.lean#L18) exists by `hs_section_direction` and is unique up to contact rows. Comparing sums in the second slot of area and pairing gives additivity. Scaling the slot gives $J(ax)=\bar aJx$. Reading area twice gives $J^2x=-x$ via `hs_section_twice`. With the recovered mark $f$ the convention is $Jf=e$. In coordinates relative to $(e,f)$ this is $J(z,w)=(\bar w,-\bar z)$.
2. **What can the diagonal see?** [QuatDiagonal](QuatDiagonal.lean#L19) tests a total additive relation $T$ and one scalar $a$ on every input via
   $$ B(Tx,x)=aB(x,x). $$
   It makes no reference to $f$, $J$, a second coefficient, a multiplication formula or an inverse. Additivity is stated for every pair of output names and every representative of their sum. Single-valuedness is not assumed.
3. **Which candidates pass?** The [exact characterization](QuatDiagonal.lean#L90) gives precisely
   $$ T_{a,b}(x)=ax+bJx $$
   for arbitrary scalar $b$. In one direction $B(Jx,x)=0$ eliminates the perpendicular term. In the other, the value at $f$ supplies both coefficients by its two projections. The diagonal at $f$ fixes the first coefficient. If two candidates agree at $y$, compare their readings at $x$ and $x+y$. [Cancellation](QuatDiagonal.lean#L44) gives their common probe against $y$. First take $y=f$ to obtain agreement at $e$, then take $y=e$ as well. The two probes separate every row. Additivity at zero supplies all output representatives. This proves pointwise equivalence even for the originally relational formulation.
4. **What can vary?** The diagonal ratio alone leaves $b$ free. [Evaluation at the mark](QuatAction.lean#L55) determines both coefficients, and [every row occurs](QuatAction.lean#L63). The diagonal characterization describes the same family for any compatible frame with the same pairing, unit and origin. The proof supplies a frame at each unit and works for every scalar turn without choosing a preferred sign.

## How multiplication is forced

Let $T_{c,d}$ act first. Expanding $J(cx+dJx)$ gives $\bar cJx-\bar d x$. Therefore [composition](QuatProduct.lean#L56) yields

$$ (a,b)(c,d)=(ac-b\bar d,\ ad+b\bar c). $$

[The converse](QuatProduct.lean#L88) proves that any pair realizing the composite at $f$ has this product. This prevents the displayed coefficient formula from entering as a premise. [Addition and multiplication](QuatDivision.lean#L19) have total single-valued outputs by rows. The [ring laws](QuatRing.lean#L129) include associativity, the unit, additive inverses, both distributive laws and invariance under changes of representative. Each action is [linear over the fixed scalars](QuatOperatorLaws.lean#L17).

For any scalar turn $i$, write $I=(i,0)$, $J=(0,1)$ and $K=(0,i)$. The negative unit is $(-1,0)$. The [generator theorem](QuatGenerators.lean#L21) gives

$$ I^2=J^2=K^2=-1,\qquad IJ=K,\quad JI=-K,\quad JK=I,\quad KI=J. $$

It distinguishes $K$ and $-K$ as rows. Commuting with $I$ removes the second coefficient. Commuting with $J$ forces the first coefficient to be fixed. [Conversely](QuatInverse.lean#L107), every such pair commutes with every element. [The fixed rows](QuatReturn.lean#L16) are closed under sum, difference, product and inverse away from zero.

## Coordinates, norm and division

For $F$ the fixed scalar rows and $i$ any scalar turn, [the scalar split](QuatBasis.lean#L23) writes each scalar uniquely as $a+ib$ over $F$. The proof uses [the trace comparison](../polar/RHPolarAngularParts.lean#L46) and cancels the invertible turn. Applying it twice gives [the four-coordinate correspondence](QuatFour.lean#L28). Every fixed quadruple occurs. Two evaluations at $f$ agree precisely when all four coordinates agree. The case of the zero operator is included.

- [Conjugation](QuatStar.lean#L20) sends $(a,b)$ to $(\bar a,-b)$. It is involutive and reverses products. Both orders with the original element give $(N,0)$ where $N=a\bar a+b\bar b$. In four fixed coordinates this is the sum of their four squares.
- [The norm](QuatConjugate.lean#L17) is fixed, nonnegative and vanishes exactly at $(0,0)$. [Its action on every diagonal](QuatNormProduct.lean#L24) is multiplication by $N$. Reading the same diagonal before and after composition proves multiplicativity. This is the squared length convention.
- [The inverse](QuatInverse.lean#L57) multiplies the conjugate by the reciprocal of $N$. The proof first excludes a zero norm and proves that the reciprocal is fixed. [Comparing a left and a right inverse](QuatStar.lean#L56) gives uniqueness even among one-sided inverses.
- [The complete root test](QuatSphere.lean#L20) characterizes the pairs in this algebra with square $-1$ by zero scalar trace and unit norm. If the perpendicular coefficient vanishes the remaining coefficient is a scalar turn. Otherwise cancellation in the second coefficient forces zero trace. [The resulting sphere](QuatSphere.lean#L78) gives all and only the triples of fixed rows with $a^2+b^2+c^2=1$ in $aI+bJ+cK$. This includes both orientations of each generator.

## Proof boundary and checks

[The public theorem](QuatReturn.lean#L50) has the original binder domains of [polar_select](../polarization/RHPolarSelection.lean#L46) at `4fe8bb34e237fd70fa1e1bedb40c763a40bf5e69`. A positive entry and the two return equations give a unit and a selected solution at every unit. The proof obtains one origin and marked plane from `rax_solution_iff` and `au_criterion`. It supplies the area representatives on that plane and a scalar turn by [turn_exists](../RHLattice.lean#L25). All the operator, ring, division and coordinate assertions are derived together before recording by `hs_member_rule`. The public conclusion contains the ordinary assertion and its recording separately.

[The closed example](QuatModel.lean#L18) starts from `polar_closed`, recovers the input by `polar_recover` and applies the general result. That model reaches 134 declarations in the `Nat` namespace. The general replay excludes the field model, `Nat`, native arithmetic operators and `DistinctAxis`. The package uses only the selection, norm and angular-parts branches in its direct Lean imports from outside the package. Neither the earlier growth criterion for four-cycles nor the abc package supplies the operator construction.

The [dependency report](FOUNDATIONS.md) identifies first uses and consumers of the 82 inherited host declarations, 14 project primitives and 13 additional recursors in the general proof. [Directions](../Directions.lean#L1) already imports `Init`. Predicate quantification, Lean`s logic and kernel, and the prepared proof archive remain dependencies. The [development guide](../DATUM-DRIVEN-LEAN-DEVELOPMENT.md) describes the separate goal of their independent recovery. No such independence or identification of the fixed field with the classical reals is claimed.

The [inventory](../verification/quaternions/summary.json) and [kernel ledger](../verification/quaternions/kernel.json.gz) cover 90 declarations in 17 new modules. All 89 general declarations are reachable from `quat_return`. The remaining new declaration is the closed example. The independent general replay checked 3,368 declarations, including 2,795 theorem statements. The full replay checked 6,626 declarations and 5,240 theorem statements, including dependencies. The checker compared the actual binder domains to the reference and rejected a corrupted proof. A second guarded build reproduced the kernel ledger byte for byte. All new declarations have axiom reports.

Use the root of this copy and the prepared compiler and archive. The checker takes the shared single-process guard with allocation and RSS limits of 9,536 MiB. The existing cycle patch is applied only to temporary copies. A saved inventory alone cannot recheck proof terms.

```sh
python3 -B audit/datum_lock.py
python3 -B audit/test_datum_lock.py
python3 -B thermodynamics/check_thermal.py
python3 -B thermodynamics/test_thermal.py
python3 -B thermodynamics/check_thermal.py --replay
python3 -B quaternions/check_quat.py --inventory
python3 -B quaternions/test_quat.py
python3 -B quaternions/report.py
python3 -B quaternions/check_quat.py --replay
```

The common lock and seven controls passed. The thermal inventory, 27 tests and guarded reference replay passed at 5,433 theorem statements. The quaternion inventory, 19 tests and dependency report passed. The negative controls include changed input, hidden dependencies through helpers and a model with an additional premise. The tests also check that the diagonal question is independent of the proposed answer and that the sphere and division assertions have their witnesses. After intentional source changes, use `python3 -B quaternions/check_quat.py --record` for a new guarded audit and `python3 -B quaternions/report.py --write` to regenerate the report before repeating the checks.
