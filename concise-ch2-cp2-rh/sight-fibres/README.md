# Where does the singularity occur?

The exceptional inputs give the **same regular point on a singular cubic** under the centered measurement. If we keep the two shifted inputs instead, we get **two distinct points on one nonsingular cubic**. Doubling the first input of the original cell also produces a nonsingular member of the centered family. [The Lean witness](FibreReturn.lean#L22) ties all four comparisons to the same solution.

| What we retain | Equation in those coordinates | What the witness proves |
| --- | --- | --- |
| The product of the shifts and the midpoint of their cubes | $Y^2=X^3$ | The reading is $(4,-8)$. The sole singular point is $(0,0)$. |
| The scaled midpoint and the signed half difference | $D^2=U(U+3)^2$ | The reading itself is singular at $(-3,0)$ with two distinct slopes. |
| Each shift separately, paired with zero | $V^2=W^3+8$ | Two distinct points have $V=0$. This curve has no singular point. |
| The centered measurement after doubling the first input | $Y^2=X^3+b'$ | $b'\ne0$. No single constant in this family fits both centered points. |

The first curve is a singular plane cubic. In the usual terminology, it fails the nonsingularity requirement for an elliptic curve. None of these comparisons identifies an arbitrary elliptic curve with the measured cubic.

## What fixes the coefficient?

Take the pairing row $a$ and the opposite row $n=-a$. In ordinary scalar notation the [coordinates](FibreGeometry.lean#L84) are

$$
u=1+a,\qquad v=1+n,\qquad k=u^3,\qquad h=v^3,
$$
$$
X=uv,\qquad h+D=Y,\qquad Y+D=k,\qquad b=D^2.
$$

The compact reading is $k$. The partner takes the reciprocal of $h$ with the existing convention for a blank. At the exceptional pair the common cube is $-8$ and the partner is a genuine inverse. The rational pole at $h=0$ is a separate case.

[The pole theorem](FibrePole.lean#L21) proves that every measurement with a vanishing denominator gives a nonsingular cubic. Both shifted cubes would have to vanish for the fibre to be singular there. [The unit paired with itself](FibrePole.lean#L36) realizes this case inside the same tables. Here $a=1$, the compact reading is $8$, the partner gives its blank value, and $(X,Y)=(0,4)$ on $Y^2=X^3+16$. The constant $16$ comes from the square of the half difference $4$.

The definition of the measurement contains no curve equation or singularity test. [The measurement theorem](FibreGeometry.lean#L107) proves

$$
Y^2=X^3+b,\qquad
\text{the fibre is singular} \iff b=0 \iff k=h .
$$

Here a *fibre* means the cubic obtained by fixing the value of $b$. The identity follows by comparing $kh=X^3$ with $(Y+D)(Y-D)$. [Uniqueness](FibreGeometry.lean#L32) shows that retaining both coordinate rows fixes $b$ up to equality of rows. Multiplication respects row equality and addition cancels. Thus one cannot remove the singularity at the exceptional **value of the parameter** by changing the constant while keeping those coordinates in this family.

## Why the observed point is regular

For $Y^2-X^3-b$, the first-order test at a point asks whether $3X^2$ and $2Y$ both vanish. [FibreCritical](FibreGeometry.lean#L24) writes this test with products and repeated sums. [FibreSingular](FibreGeometry.lean#L28) asks for such a point satisfying the equation. These are definitions of the tests. The theorem derives their answers.

1. The recovered arithmetic gives a nonzero triple of the unit, injective doubling on rows, and the zero-product rule. [Both coefficients vanish](FibreGeometry.lean#L41) only if $X=Y=0$. The equation then forces $b=0$. Conversely the origin witnesses singularity at $b=0$.
2. If a measured point were singular, then $D^2=b=0$ gives $D=0$, and $Y=0$ forces $k=h=0$. The two shifted inputs would both vanish. Their equality would force $a=n$, and $a+n=0$ would then force $a=0$. This would give $1=0$. [The nonvanishing proof](FibreGeometry.lean#L94) excludes this for every measurement.
3. At infinity the homogenized equation $Y^2T=X^3+bT^3$ reduces to $X^3=0$. [The infinity lemma](FibreGeometry.lean#L74) proves that $Y^2$, the remaining $T$ coefficient there, is nonzero for a nonzero representative. This is the explicit algebraic check at infinity. The development does not construct a general theory of projective schemes.

A useful coordinate check outside the formal statement is $Y=4-3X$. On the zero fibre, substituting the line gives $X^3-(4-3X)^2=(X-1)(X-4)^2$. The double root at $4$ records tangency. At $(4,-8)$ the partial derivative $2Y=-16$ already rules out a singular point.

## Where the two branches meet

Keep the signed half difference $D$. Write $U=a^2$ and $T=U+3$. [The expansion](FibreJoint.lean#L35) groups the two shifted cubes into their even and odd terms. [The joint calculation](FibreJoint.lean#L63) identifies these terms with the midpoint and half difference of the very same cell, including the same $b$.

$$
Y=1+3U,\qquad D=aT,\qquad D^2=b=U(U+3)^2 .
$$

Thus we can plot $(U,D)$ using $U=(Y-1)/3$. This equation describes a different plane curve from the one obtained by fixing $b$. Its [first-order test](FibreJoint.lean#L28) asks whether $2D$ and $T^2+2UT$ vanish. [The proof](FibreJoint.lean#L111) gives the following equivalences for the measured points.

$$
\text{joint reading is singular}
\iff T=0
\iff k=h\ \text{ and }\ a\ne n .
$$

This extra inequality matters. At the zero input we have $k=h=1$, so the centered fibre is singular. Yet the joint reading $(0,0)$ is regular because $T=3$. For the exceptional pair $T=0$ and $D=0$. Off $T=0$, the equation $Tr=D$ determines the input row $r=a$ uniquely. At the crossing the [slope test](FibreJoint.lean#L104) proves that $r^2=U$ has exactly the two distinct solutions $a,n$ up to row equality.

In geometric language the translated equation is $D^2+3T^2=T^3$. Its quadratic part gives the tangent directions $D=rT$ with $r^2=-3$. That is why the exceptional joint point is called a node. The formal results are the polynomial identities, vanishing tests and slope classification. They do not assume an analytic topology or a general theory of branches. To draw the crossing with real axes, restrict to imaginary $a$ and use $(U,\operatorname{Im}D)$. This is a complex-coordinate illustration.

## Why the examples belong together

[The collision](../observability/SightCollision.lean#L61) constructs two distinct opposite pairing rows with product three. Write them as $a_+,a_-$, or $\pm i\sqrt 3$ in complex coordinates. Their shifted cubes both equal $-2^3$. Their shifted product is $1+3$, and the midpoint equals their common cube. [The equal-cubes classification](../observability/SightLoss.lean#L50) shows that the centered cubic is singular precisely at the zero pairing row and these two rows. The zero pairing gives $(1,1)$ in ordinary coordinates. It is important to distinguish the zero input from the origin of the plane cubic.

For the fixed cubic take $W=1+a_\pm$ and $V=0$. The value $8$ is the cube of the doubled unit. Since $W^3=-8$, both points belong to the indicated curve. Cancellation of the unit proves their distinctness. Nonvanishing of the doubled unit implies nonvanishing of its cube. This comparison uses a different coordinate assignment. It supplies no change of coordinates carrying a singular cubic isomorphically to a smooth one.

For the last comparison, [fibre_change](FibreWitness.lean#L19) doubles the first argument of the cell with the original second argument held fixed. Equality of the new shifted cubes would make the two opposite cells agree at both scales. [The two-scale result](../observability/SightScale.lean#L77) would force the original pairing rows to agree, contradicting their construction. The new partner again has a genuine inverse. This argument uses no choice of a cube root of two.

## What follows from the datum

[The public theorem](FibreReturn.lean#L128) has the exact input of [polar_select](../polarization/RHPolarSelection.lean#L46) at `4fe8bb34e237fd70fa1e1bedb40c763a40bf5e69`. It uses a type, a binary relation, one positive entry and the two return equalities. It constructs a unit and supplies the [laws](FibreReturn.lean#L91) at every admissible unit. Equality of scalar names throughout means `SameRow`, agreement on all contacts.

* `polar_select` supplies the solution for each unit. [fibre_solution](FibreReturn.lean#L108) applies to any such solution. `rax_solution_iff` and `au_criterion` supply the marked arithmetic and the two table formulas. The recovered origins, sums, products and pairing belong to this solution.
* `ap_total`, `ac_total` and [sight_cubic](../observability/SightCubic.lean#L86) supply coordinates for every cell. The regularity and singularity criteria apply to **all** tuples satisfying the coordinate definition. [fibre_example](FibreReturn.lean#L44) supplies actual witnesses for both outcomes.
* `hs_member_rule` records the result only after its proof. [fibre_model](FibreModel.lean#L19) uses `polar_closed` and `polar_recover` to obtain an instance of the original datum and then invokes `fibre_return`. The natural-number-indexed concrete tower enters only through that closed instance.

The first open implication is whether the datum singles out a particular curve interpretation independently of our choice of observations. The centered coordinates and the fixed shifted comparison are defined questions. Their answers are forced. Selecting a unique interpretation would require a criterion derived from the datum and a proof identifying all realizations that satisfy it. Two inequivalent candidates meeting that same criterion would refute uniqueness. The comparisons here already refute the narrower claim that a single constant $b$ fits every centered reading.

## Checking the proof

Run from the RH directory with the [prepared compiler and base archive](../polarization/README.md#verification).

```sh
python3 -B audit/datum_lock.py
python3 -B audit/test_datum_lock.py
python3 -B observability/check_sight.py --inventory
python3 -B sight-fibres/check_fibres.py --build
python3 -B sight-fibres/check_fibres.py --replay
python3 -B sight-fibres/check_fibres.py --inventory
python3 -B sight-fibres/test_fibres.py
```

[The checker](check_fibres.py) pins the observability inventory, compiler, base proofs and direct-cycle patch. It applies the patch only in temporary staging. It uses the shared single-process guard and a 9,536 MiB ceiling. The incremental build can reuse checked modules. Replay re-elaborates the source list and checks the general proof separately from the model in an initially empty kernel. The audit compares the actual three binder domains to the reference, the original selection closure, common predecessor declarations and the theorem records. [The negative controls](test_fibres.py) alter only in-memory copies.

The mathematical files import only the local `SightReturn` and fibre modules. Quantification, implication, equality, existence, conjunction, disjunction, elimination and checking still use Lean. The [inventory](../verification/sight-fibres/summary.json) lists inherited rules, example users and affected groups. The [kernel ledger](../verification/sight-fibres/kernel.json.gz) records statements and direct dependency edges. These records require the prepared proof suppliers for replay. No inherited rule has been eliminated or tested with its supplier disabled here. [Eliminating those dependencies and checking proofs independently](../DATUM-DRIVEN-LEAN-DEVELOPMENT.md#the-long-term-goal-is-to-replace-lean) remain open.

### Verification record

The guarded build and fresh replay passed for all 79 sources. All 30 new declarations reported no axioms. The kernel checked 6,579 declarations and 5,196 theorem statements including the closed model. The general proof alone used 3,321 declarations and 2,751 theorems, with no natural-number tower. Its three input domains matched the locked theorem, and the kernel rejected a corrupted proof. The inventory and all 20 fibre tests passed, as did the observability inventory and seven common datum tests.

Two earlier replays stopped when the memory guard could not confirm an acceptable resident size on different inherited modules. The package checker now discards the interrupted module's output and permits at most two retries for this guard message under the same lock and limits. A Lean error fails the run.

The separate thermodynamics check initially saw a changing source list and an older ledger. Once its concurrent replay finished, the saved check and all 125 tests passed. Its fresh 33,119,296-byte inventory matched the decompressed thermodynamics ledger byte for byte. That replay was shared with the thermodynamics work. The fibre replay was run separately.
