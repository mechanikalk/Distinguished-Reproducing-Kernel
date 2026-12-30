# Angular volume and curvature of the selected kernel

The [main theorem](polar/RHPolarClosure.lean#L55) takes the existing Lean proposition `Concise.ContactInput.datum Q` as its sole premise. It recovers one unit, blank, perpendicular unit and pair of observed tables. The [geometric laws](polar/RHPolarClosure.lean#L25) are proved on that frame and recorded together. The proof applies to [every solution with distinct scalar names](polar/RHPolarClosure.lean#L41). A [closed example](polar/RHPolarClosure.lean#L71) supplies the input internally and reads the laws back.

The starting point for kernel selection remains the [original observation test](RHShearClosure.lean#L25). Write $\epsilon=+1$ for the compact chart and $\epsilon=-1$ for the ball. For a point $x$, put $\rho^2=\langle x,x\rangle$ and $D=1+\epsilon\rho^2$. The [origin measurements](polar/RHPolarContrastAt.lean#L59) determine the positive normalizing factor $C$ by $C^2D=1$. Let $S=C\rho$. Then

$$
C^2+\epsilon S^2=1,\qquad J_\epsilon=C^6=D^{-3}.
$$

Here $J$ is the determinant of the recovered metric response. The compact diagonal is $D^3$ and the partner diagonal on the ball is $D^{-3}$. The positive normalized amplitudes against the origin are $C^3$ and $C^{-3}$ respectively, each using its own sign. This gives the multiplicative form of the contrast identities.

## Why the angular factor is cubic

At the unit $e$ the first change in squared norm in direction $a$ is $\langle a,e\rangle+\langle e,a\rangle$. An angular direction makes it zero. For every recovered quarter-turn $i$, the [coordinate theorem](polar/RHPolarAngularLaws.lean#L43) gives

$$
\langle a,e\rangle=i u,\qquad
\langle a,f\rangle=v+i t,\qquad
u^*=u,\quad v^*=v,\quad t^*=t .
$$

Every triple of fixed scalars occurs. Two directions have the same row exactly when all three coordinates agree. Addition and multiplication by fixed scalars act coordinate by coordinate. Here “real” means fixed by the recovered adjoint.

To measure an unknown angular multiplier $p$, scale three tangent vectors by $\rho$ and compare their oriented volumes before and after. The [transport theorem](polar/RHPolarTransfer.lean#L46) says the test passes exactly for $p=\rho^3$, including at zero. Evaluating the three unit coordinate directions forces the multiplier. Applying the determinant law to arbitrary triples proves sufficiency. The [volume definition](polar/RHPolarJacobian.lean#L22) uses this comparison. The checker rejects even an indirect dependence of this definition on the cube.

## Why the two signs give the same exponents

Write $V,W$ for the first coefficients of $C,S$ in a local parameter with unit oriented area velocity. The two equations are

$$
CV+\epsilon SW=0,\qquad CW-SV=1 .
$$

The [unique solution](polar/RHPolarTurn.lean#L58) is $V=-\epsilon S$ and $W=C$. These variables are defined by the conic and its tangent equations. To find the first coefficient $z$ of the affine radius, use $C\rho=S$. Its linear term requires $Cz+\rho V=W$. The [speed theorem](polar/RHPolarSpeed.lean#L26) forces $C^2z=1$ and hence $z=D$.

We use the manuscript's convention that the radial parameter is twice this local parameter. This accounts for the factor $1/2$. The [Jacobian theorem](polar/RHPolarJacobian.lean#L54) now gives

$$
\boxed{\displaystyle
A_\epsilon=\rho^3 J_\epsilon\frac D2
=\frac{\rho^3}{2D^2}=\frac12 S^3 C .}
$$

Where $\rho\ne0$, the [first coefficient of the product](polar/RHPolarDrift.lean#L21) determines the logarithmic rate $H$ by

$$
2H=3\frac C S-\epsilon\frac S C=\frac3\rho-\epsilon\rho .
$$

These are local algebraic statements. They use neither an integrated distance function nor a choice of angular measure.

## Endpoint tests

On the ball set $\delta=1-\rho$ and $g\rho=\delta$. The exact excess is $H-2=g+g\delta/2$. The [uniform bound](polar/RHPolarBall.lean#L35) on the selected partner says

$$
\forall \eta>0\ \exists b>0,\qquad
0<D<b,\ \rho\ne0\quad\Longrightarrow\quad 0<H-2<\eta.
$$

The proof uses $y=\eta/2$ and $b=y/(1+y)$. The [existence argument](polar/RHPolarLimit.lean#L21) constructs a nonzero ball point below every positive threshold. On the compact face the [homogeneous closing point](polar/RHPolarGerm.lean#L89) has $C=0$, where the extended product $S^3C$ vanishes.

Near the common origin, [factorization](polar/RHPolarGerm.lean#L21) and [four doublings](polar/RHPolarGerm.lean#L48) give

$$
(1+C)(S^3-2A_\epsilon)=\epsilon S^5,\qquad
(1+C)\big((2S)^3-16A_\epsilon\big)=8\epsilon S^5.
$$

This identifies the leading cubic coefficient in the coordinate $2S$. Manuscript item 22 remains partial. Identifying the expansion in integrated geodesic radius and the infinite-radius interpretation of the ball limit requires further work.

## Connection and closed cycles

The [normalized lift equations](polar/RHPolarConnectionJet.lean#L24) determine the first coefficient of the lift. Pairing it with the lift gives the [unique skew connection](polar/RHPolarConnectionForm.lean#L71)

$$
2D\alpha_x(u)=\epsilon\big(\langle u,x\rangle-\langle x,u\rangle\big),
\qquad \alpha_x(u)^*=-\alpha_x(u).
$$

The alternating difference of first coefficients gives [curvature](polar/RHPolarConnectionOmega.lean#L37) $F_\epsilon=i\epsilon\omega_\epsilon$ for every recovered quarter-turn. All calculations use the convention that the interior signed diagonal is positive. The manuscript uses the opposite sign for the ball's homogeneous form.

For a finite closed walk, the product of unit phases of its signed base pairings exists exactly when every visited edge pairing is nonzero. It equals the [phase of the cycle product](polar/RHPolarPhase.lean#L83). The endpoint factors cancel under [chart transformations](polar/RHPolarPhaseReturn.lean#L33). At length three this gives the phase of the signed triangle. These statements concern the signed base pairing before cubing. The differential transformation law of the connection remains separate.

## Proof and premise audit

The [equivalence](polar/RHPolarClosure.lean#L63) uses the solution and its distinct axis to recover the datum in the reverse direction. Membership records a proposition after proof. Reading a conditional proposition back preserves its conditions.

The [new inventory](verification/polar/inventory.tsv) contains 87 theorems, 29 source definitions and one generated pattern matching helper in 28 modules. The [joint replay](verification/polar/totals.json) checked 14,702 declarations including 11,645 theorem statements in a fresh trust-zero kernel, with 89 additional generated recursors. It rejected a corrupted existence proof and an incorrect translation of the inventory. The proof closure has no axiom declarations, proof holes or Mathlib dependency.

The [argument inventory](verification/polar/occurrences.tsv) records 38,830 proposition inputs. Automatic applications supply 13,395 occurrences across the two presentations. [Fourteen further inputs](verification/polar/direct.tsv) are verified at the calls where they are supplied. These counts concern uses of arguments in Lean. They do not count independent foundational axioms.

The [historical comparison](verification/polar/claims.tsv) links 160 of 198 named assertions to internal results. Of the [ten new comparisons](scope/polar.tsv), nine give internal results and one is partial. The other 38 named assertions have no mapping. The exact historical claims retain their separate review status.

To check saved evidence and the new tests without launching Lean, run

~~~sh
python3 -B audit/check_polar.py --inventory
python3 -B audit/test_polar.py
~~~

A fresh replay uses `python3 -B audit/check_polar.py` with the pinned executable and one worker under the 9,536 MiB guard.
