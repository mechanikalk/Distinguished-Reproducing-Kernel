# The two defects at a Riemann zero

[The interval test](#two-intervals-and-one-norm-comparison) reads the two defects directly. The [one-column test](#one-column-on-the-two-deletions) gives the corresponding operator criterion in Lean.

[Keeping both roots](#one-projection-test-with-inner-product-three) gives two lines with mixed entry three. Their projections commute exactly on the critical line for common complex powers. An alternative [using the coefficients directly](#when-commutation-suffices) works at nonreal heights.

The [comparison using one fixed direction](#one-transverse-reading-per-prime) works in the same order on both faces. Lean proves the ordering law for independent splits. With a common complex exponent the gap gives a [sharp bound on the squared distance from the critical line](#how-large-is-the-gap).

The leading coefficients of three paired functions, before deletion and after deleting \(2\) or \(5\), give [one compact point](#one-point-for-both-defects). A single [comparison with its mirror](#one-raw-kernel-comparison) tests both local defects, even at a multiple zero. The [Lean proof](#the-weak-inequality-in-lean) derives the bound and its equality case from the contact datum. An argument forcing equality at every nontrivial zeta zero [remains open](#which-direction-is-open).

The [two motion magnitudes](#comparing-the-two-magnitudes) give a direct test with these defects. For other views of the same data see the [height-independent comparison](#one-comparison-of-two-paired-defects), the [common orbit on the two tables](#one-orbit-for-the-two-primes), the [product tests at norm 10](#two-product-tests-at-norm-10), [inclusion-exclusion](TEN.md) and the [single-prime calculation](DELETION.md). The last section [tests the role of the scale](#exactly-which-scale-a-finite-correction-requires) by changing another Euler factor.

## Read a defect at the zero itself

Let \(0<\Re\rho<1\) and \(\zeta(\rho)=0\). Use the Riemann zeta function itself. For \(d=1,2,5,10\), keep the terms in the Dirichlet series indexed by integers coprime to \(d\). By inclusion-exclusion in the [half-plane of convergence](https://dlmf.nist.gov/25.2.E1) and then continuation,
\[
 \zeta_{(d)}(s)=\prod_{p\mid d}(1-p^{-s})\,\zeta(s),
 \qquad G_d(s)=\zeta_{(d)}(s)\zeta_{(d)}(1-s).
\]
The product here runs over the distinct rational primes dividing \(d\). Continue each function before multiplying the two faces. This construction needs no common Euler product in the strip.

Let \(k\) be the order of vanishing of \(G_1\) at \(\rho\), and let \(c_d\) be the coefficient of \((s-\rho)^k\) in \(G_d\). If \(\rho\) has multiplicity \(m\) for \(\zeta\), then \(k=2m\) by the [functional equation](https://dlmf.nist.gov/25.4.E2), whose multiplier is regular and nonzero in the strip. Only \(c_1\ne0\) is needed below.

Every removed multiplier is nonzero in the strip because both \(p^{-s}\) and \(p^{s-1}\) have modulus less than one. Thus all four functions have order \(k\). Multiplying their Taylor series gives
\[
 \frac{c_n}{c_1}=(1-n^{-\rho})(1-n^{\rho-1}),\qquad
 \boxed{\delta_n(\rho)=-n\,\frac{c_n}{c_1}
       =n^\rho+n^{1-\rho}-(n+1)},\qquad n=2,5.
\]
In particular \(c_{10}c_1=c_2c_5\). The ratio is between the first nonzero coefficients, so it never divides a zero value by a zero value. It also gives precisely the [local determinant at unit exponent](LOOPS.md#with-the-prime-dependent-shifts). Norm \(5\) occurs at two Gaussian prime ideals. The calculation uses one copy of the local factor, as in deletion of the rational prime \(5\).

## Two intervals and one norm comparison

[Which operator is self-adjoint](POSITIVITY.md) distinguishes the two individual projectors from their product. The [two disks](POSITIVITY.md#two-disjoint-tests-of-the-proposed-transfer) test whether the two-step determinants can detect every zeta zero.

There is a test that uses only the two defects and does not choose roots. Normalize \(u_n=c_n/c_1=-\delta_n/n\) and mark the two real endpoints
\[
  l_n=(1-1/\sqrt n)^2,\qquad h_n=(1+1/\sqrt n)^2.
\]
Measure the length of the broken line from \(l_n\) to \(u_n\) to \(h_n\), divided by the direct distance,
\[
 L_n=\frac{|c_n-l_nc_1|+|c_n-h_nc_1|}{(h_n-l_n)|c_1|}.
\]
The triangle inequality gives \(L_n\ge1\), with equality exactly on the **closed segment** \(u_n\in[l_n,h_n]\). This includes the repeated-root endpoints. Reality alone would allow points beyond either endpoint.

Set \(S_n=n+1-nu_n\). Take either root \(U_n\) of \(X^2-S_nX+n=0\) and set \(V_n=n/U_n\). The roots are nonzero and \(U_n+V_n=S_n\). Then \(S_n\pm2\sqrt n=(U_n\pm\sqrt n)^2/U_n\). Adding absolute values cancels the cross terms and gives
\[
 L_n=\frac{|S_n-2\sqrt n|+|S_n+2\sqrt n|}{4\sqrt n}
     =\frac{|U_n|^2+n}{2\sqrt n\,|U_n|}.
\]
Thus \(L_n=1\) exactly when \(V_n=\bar U_n\). For the analytic substitutions \(U_n=n^\rho\), this is simply
\[
 \boxed{L_n=\cosh((\Re\rho-\tfrac12)\log n).}
\]
Each interval separately detects the line, even at height zero. Using both primes also gives an order comparison. The shared exponent forces \(L_5\ge L_2\), with equality only on the line. Showing \(L_5\le L_2\) at every nontrivial zero of the original zeta function would therefore suffice. This step remains open.

The [one-column test](#one-column-on-the-two-deletions) measures \(r=\|RB\|^2/\|B\|^2\) for any ordering of the two pairs. Its average over all four orderings has a particularly short formula,
\[
 \boxed{\quad\overline r-1=\frac89\big(L_2^2 L_5^2-1\big).\quad}
\]
Indeed \(4L_n^2=E_n+2\), and the [two denominators](#recover-both-traces-without-ordering-the-roots) give \(18\overline r=D_++D_-=2+(E_2+2)(E_5+2)\). This identity also holds for independent splits. Both \(L_n\) are at least one, so none of the four norm increases can cancel another.

The [internal calculation](RHIntervalRoots.lean#L88) uses the equivalent distances from \(S_n\) to \(\pm 2\sqrt n\). It constructs the roots, proves uniqueness of the relative length and determines the equality case. The [joint test](RHIntervalReturn.lean#L73) gives the nonnegative sum \(L_2+L_5-2\) and its zero criterion for every ordering. The analytic hyperbolic cosine formula and the average over the four orders use ordinary complex numbers outside Lean. The [contour experiment](check_coefficients.py) measures the three coefficients, evaluates the distances and separately applies all four matrices to their second columns. The mean squared norm ratio was 1 to working precision at the first sampled zeta zero and about 1.047730226 at the [modified-factor control](#which-part-needs-a-global-argument). The [finite tests](test_continuants.py) include both endpoints, complex rescaling of the reference, and height zero. These examples test the formulas only.

## One projection test with inner product three

Use the two roots of each local quadratic. Write \(U_n,V_n\) in either order. The two defects determine their sums and products,
\[
 U_n+V_n=n+1+\delta_n,\qquad U_nV_n=n,\qquad n=2,5 .
\]
These are precisely the [local determinant coefficients](RHLocalFactor.lean#L18). At \(X=1/n\) one gets
\[
 (1-U_nX)(1-V_nX)=1-(n+1+\delta_n)X+nX^2
 \quad\Longrightarrow\quad D_n(1/n,\delta_n)=-\delta_n/n=c_n/c_1 .
\]
The two [local diamond steps](RHLocalDiamond.lean#L57) can therefore use different shifts. The argument below compares their roots. It makes no identification of either shift with the [shared spectral parameter](LOOPS.md#with-one-shared-shift).

The [frame](RHTwoFive.lean#L23) supplies \(p_2=1+i,\ p_5=2+i\) with \(p_n\bar p_n=n\). Form
\[
 A=\left(1,\frac{U_2}{p_2},\frac{U_5}{p_5}\right)^T,\qquad
 B=\left(1,\frac{\bar V_2}{p_2},\frac{\bar V_5}{p_5}\right)^T .
\]
The important cancellation happens before any zero test. With the form linear in its first argument,
\[
 \boxed{h(A,B)=1+\frac{U_2V_2}{2}+\frac{U_5V_5}{5}=3.}
\]
Let \(P_A,P_B\) be the rank-one orthogonal projections onto these columns. Commuting rank-one projections have equal or orthogonal lines. The mixed entry three excludes orthogonality. Equal lines here have equal columns because the leading entries are one. Therefore
\[
 \begin{aligned}
 P_AP_B=P_BP_A
 &\quad\Longleftrightarrow\quad \operatorname{tr}(P_AP_B)=1\\
 &\quad\Longleftrightarrow\quad V_2=\bar U_2\ \text{and}\ V_5=\bar U_5 .
 \end{aligned}
\]
This criterion works even at repeated roots. Swapping the roots at either prime preserves the truth of the test. The two projectors must be compared as operators. Equality of the traces in opposite orders holds automatically.

**What is proved in Lean.** The [return theorem](RHReciprocalReturn.lean#L71) starts with the contact datum alone. The [closed model](RHReciprocalReturn.lean#L80) also constructs the carrier. Inside the [laws](RHReciprocalReturn.lean#L25), choose any nonzero aligned first roots and any two nonzero reference coefficients. The [deletion construction](RHReciprocalDeletion.lean#L29) produces the partner roots, both one-sided deletions and both shifts for the same paired reference coefficient. For a reference pair \(a,c\), the deleted coefficients \(b,h\) satisfy
\[
 U_n(a-b)=a,\qquad V_n(c-h)=c,\qquad nbh+\delta_n ac=0 .
\]
The [normalization](RHReciprocalAxis.lean#L18), [pairing](RHReciprocalPair.lean#L32) and [projector comparison](RHReciprocalProjector.lean#L23) give the displayed equivalences. Commutation is also equivalent to centrality of both first-side deletion actions on the compact table, and separately to centrality of both reflected actions on the partner table. Centrality includes preservation of every raw output. No preservation hypothesis is imposed on a deletion. The original construction starts from first roots and constructs their partners. The [quadratic proof](RHIntervalRoots.lean#L24) now recovers both from any given sum and product on the scalar axis. No general splitting theorem for higher degree is used.

**An exact check.** Take \(U_n=2p_n,\ V_n=\bar p_n/2\) at both primes. The product identities hold and all four roots differ from one. The columns are \(A=(1,2,2)\) and \(B=(1,1/2,1/2)\). We get \(h(A,B)=3\) but \(\operatorname{tr}(P_AP_B)=9/(9\cdot3/2)=2/3\) and \(\|[P_A,P_B]\|_F^2=4/9\). This is a test with independent splits. Neither the common-exponent condition nor a zeta zero is claimed.

**What uses complex analysis.** For the actual coefficients above the quadratic factors with \(U_n=n^\rho,\ V_n=n^{1-\rho}\). Write \(\rho=\sigma+it\). The adjoint condition at either prime reduces to \(n^{1-\sigma}=n^\sigma\), also at height zero. Thus
\[
 \boxed{P_AP_B=P_BP_A\quad\Longleftrightarrow\quad\sigma=\tfrac12.}
\]
The products \(U_nV_n=n\) force the mixed entry three at every exponent. They do not force commutation. An independent argument that **zeta zeros force commutation** would prove RH. The [change at 3](#which-part-needs-a-global-argument) preserves the local equations at 2 and 5 while producing a zero that fails this test.

### Recover both traces without ordering the roots

This calculation in ordinary complex numbers connects the two root orderings to the [product and quotient readings](TEN.md). Put \(a=|U_2|^2/2,\ b=|U_5|^2/5\). The squared norms of the last two entries of \(B\) are \(a^{-1},b^{-1}\). Thus
\[
 \eta=\operatorname{tr}(P_AP_B)=9/D,\qquad D=(1+a+b)(1+a^{-1}+b^{-1}).
\]
Reversing one pair inverts just one of \(a,b\). Reversing both leaves \(D\) unchanged. Compute \(E_n\) using only the measured coefficients,
\[
 S_n=n+1-n\,c_n/c_1,\qquad
 E_n=\frac{|S_n|^2+|S_n^2-4n|}{2n}.
\]
The [discriminant identity](#one-comparison-of-two-paired-defects) gives \(E_2=a+a^{-1},\ E_5=b+b^{-1}\). Expanding the two products gives the two possible denominators in increasing order,
\[
 D_\pm=3+E_2+E_5+
 \frac{E_2E_5\ \pm\sqrt{(E_2^2-4)(E_5^2-4)}}2,\qquad D_-\le D_+ .
\]
The square root here is the nonnegative real one. With \(d=|2\sigma-1|\), choosing both larger roots first gives \(a=2^d,\ b=5^d\). The two readings become
\[
 D_-=3+E_2+E_5+E_{5/2},\qquad
 D_+=3+E_2+E_5+E_{10},\qquad E_r=r^d+r^{-d}.
\]
Both are strictly increasing in \(d\ge0\) and start at nine. The gap between reciprocal traces is independent of the naming of the two pairings,
\[
 9\left|\frac1{\eta_1}-\frac1{\eta_2}\right|
 =D_+-D_-=4\sinh(d\log2)\sinh(d\log5).
\]
On \(0\le d\le1\), the sharp bounds are
\[
 4\log2\log5\,d^2 \le D_+-D_- \le \frac{36}{5}d^2 .
\]
Indeed \(\sinh(cx)/x\) increases for \(c,x>0\) by its power series. Evaluate the limiting ratios at zero and one. Unlike a test based only on phases, this comparison is uniform in the height. For **independent** root pairs, equality of the two traces needs only one of \(a,b\) to be one. Commutation needs both. The common exponent is what makes the two criteria equivalent here.

The [matrix checks](test_continuants.py) include independent rational columns and all four root orderings on a grid. The [contour experiment](check_coefficients.py) recovers the roots from the coefficients and checks both measured traces against the formula and the separate product and quotient readings. The squared Frobenius norms of the commutators in the two relative orders were below \(2\cdot10^{-29}\) at the first sampled zeta zero and about \(0.05678,\ 0.11513\) at the off-line control. These are floating-point checks. The trace formulas for common complex powers and the estimates are outside the Lean replay.

### What reproduces before imposing self-adjointness

There is a single matrix behind the two lines. In ordinary complex notation put
\[
 R=\tfrac13 A B^\dagger,\qquad A=(1,\alpha,\beta)^T,\quad
 B^\dagger=(1,\alpha^{-1},\beta^{-1}).
\]
Every split gives \(R^2=R\) and \(\operatorname{tr}R=1\), since \(B^\dagger A=3\). In fact \(R_{ij}=A_i/(3A_j)\), so **every closed product of its entries** telescopes,
\[
 R_{i_1 i_2}\cdots R_{i_m i_1}=3^{-m}.
\]
These cycles cannot distinguish the example \(A=(1,2,2)\) from a unitary split. This statement concerns the entries of \(R\) only. The earlier prime transfer matrices are different operators.

The adjoint detects exactly the missing information. The range of \(R\) is the first line and the range of \(R^\dagger\) is the second. If \(R=R^\dagger\) they coincide and then \(A=B\). Conversely \(A=B\) gives \(R=P_A=P_B\). Taking the trace after expanding the square of the skew-adjoint part gives
\[
 \boxed{\left\|\frac{R-R^\dagger}{2}\right\|_F^2
  =\frac{\operatorname{tr}(R^\dagger R)-1}{2}
  =\frac{D-9}{18}
  =\frac{1/\eta-1}{2}.}
\]
Thus the self-reproduction equation holds identically. The extra equality at issue is preservation of the adjoint relation. It can also be tested by contractivity, since the squared operator norm of this rank-one map is \(D/9\ge1\). This is a projection onto a line, so it cannot act as an isometry on the entire three-dimensional space.

For common powers, replacing each \(E_r\) in \(D_-\) by \(2\cosh(d\log r)\) gives a quantitative consequence valid for **either** ordering,
\[
 \left\|\frac{R-R^\dagger}{2}\right\|_F^2
 \ge \frac{d^2}{18}\left((\log2)^2+(\log5)^2+(\log(5/2))^2\right).
\]
The bound follows from \(2(\cosh x-1)\ge x^2\). It is sharp as \(d\) tends to zero in the aligned order. The hyperbolic estimate and Frobenius notation use ordinary complex analysis. The idempotence, adjoint, trace identities and contraction criterion are [proved in Lean](OPERATORS.md). The [finite tests](test_continuants.py) check the identities with exact rational entries, and the [numerical experiment](check_coefficients.py) constructs \(R\) from the measured roots in all four orders.

### One column on the two deletions

The [joint Lean theorem](RHObliqueReturn.lean#L40) constructs the two deletion laws, the operator criterion and two explicit examples using the same recovered frame. Its [model](RHObliqueReturn.lean#L49) has no inputs. In this notation \(RB=(\|B\|^2/3)A\), so
\[
 \frac{\|RB\|^2}{\|B\|^2}=\frac{\|A\|^2\|B\|^2}{9}=\frac1\eta .
\]
The [compact residual](OPERATORS.md#the-compact-norm-test) proves that this ratio is at least one. The [equivalences](RHObliqueExample.lean#L60) and the nonzero mixed entry give
\[
 \|RB\|^2\le\|B\|^2\iff R=R^*\iff P_AP_B=P_BP_A
 \iff V_2=\bar U_2\ \text{and}\ V_5=\bar U_5 .
\]
The first inequality is a test on just \(B\). No assertion that the deletion itself preserves the metric enters the proof.

* The [positive example](RHObliqueWitness.lean#L82) takes \(U_n=p_n,\ V_n=\bar p_n\). Both columns are \((1,1,1)^T\) and the ratio is one.
* The [negative example](RHObliqueWitness.lean#L41) takes \(U_n=-1,\ V_n=-n\) with reference coefficients one. The deleted coefficients are \(2\) and \(1+1/n\). The two paired ratios are \(3,12/5\), so the defects are \(-6,-12\). All are real and nonzero. The same mixed entry three, idempotence and trace one still hold. Now the squared lengths are \(17/10\) and \(8\), giving \(r=68/45,\ \eta=45/68\) and \(\operatorname{tr}((R-R^*)^2)=-46/45\). The two polar lines differ.

Lean proves the two outcomes, including the failure of contraction and commutation in the second example. The displayed numerical evaluations follow by substitution. The negative example is an independent algebraic split. Its first roots have modulus one, so it cannot arise from an exponent in the open strip. It shows why reality of the two defects alone does not force self-adjointness for unrestricted input. For the **same nonreal exponent** at both primes, [the two frequencies](#why-two-reality-tests-also-suffice) exclude that possibility.

## When commutation suffices

Make one column from the three leading coefficients and normalize its first entry to one. In this section write
\[
 u_n=c_n/c_1=-\delta_n/n,\qquad
 Z=(1,u_2,u_5)^T,\qquad D=Z^\dagger Z,\qquad
 P=\frac{ZZ^\dagger}{D},\quad Q=\frac{\bar Z Z^T}{D}.
\]
Both are rank-one orthogonal projectors. Applying them in the two orders gives a single test
\[
 \boxed{PQ=QP\quad\Longleftrightarrow\quad \Re\rho=\tfrac12}
 \qquad(0<\Re\rho<1,\ \Im\rho\ne0).
\]
Away from zeros define \(u_n\) directly by the deletion multiplier above. The equivalence holds there too. Its use at a zero requires **a reason for the two orders to agree**.

**Geometry in Lean.** The [theorem from the datum](RHDefectProjectorReturn.lean#L63) recovers the same tables for both prime readings. It takes arbitrary aligned coefficients \(a,b,c\), with \(a\) nonzero, constructs both shifts by \(az_2=-2b,\ az_5=-5c\), and [produces a normalized point and mirror](RHDefectProjector.lean) from \(b/a,c/a\). It treats every representative. The [commutation predicate](RHDefectCommutation.lean#L23) compares the outputs in both orders on every input, up to contact rows. On the compact face the [trace and spread calculations](PROJECTORS.md#spread-from-two-orders-of-projection) give
\[
 \eta=\operatorname{tr}(PQ)=\frac{|1+u_2^2+u_5^2|^2}{D^2},
 \qquad -\operatorname{tr}([P,Q]^2)=2\eta(1-\eta).
\]
The unit trace condition \(\eta=1\) is equivalent to both shifts being self-adjoint. The [commutation proof](RHDefectCommutation.lean#L81) allows one further case, \(\eta=0\), when the two lines are orthogonal. For example \(u_2=i,\ u_5=0\) gives orthogonal lines and both products vanish. The [distance lemma](RHShortMirror.lean#L18) rules this out when the squared affine distance is below four. Indeed orthogonal lifts \((1,x),(1,y)\) satisfy \(\|x-y\|^2=4+\|x+y\|^2\).

**Why 2 and 5 work.** The following calculation uses ordinary complex powers outside Lean. Write \(\rho=\sigma+it\), \(u_n=X_n+iY_n\). In the open strip,
\[
 Y_n=(n^{-\sigma}-n^{\sigma-1})\sin(t\log n),\qquad
 |Y_n|<1-1/n .
\]
Thus the squared distance from \(x=(u_2,u_5)\) to its mirror is
\[
 4(Y_2^2+Y_5^2)<4\left(\tfrac14+\tfrac{16}{25}\right)
 =\tfrac{89}{25}<4 .
\]
Equivalently, \(\Re(1+u_2^2+u_5^2)>11/100\). This excludes the orthogonal case everywhere in the strip. Commutation now forces both imaginary parts to vanish. Off the line and at nonzero height, this would force [equal positive powers of 2 and 5](#why-two-reality-tests-also-suffice). On the line \(Z\) is real, so \(P=Q\). Real \(s\) also give \(P=Q\) and are excluded in the boxed statement.

### How far the lines stay from orthogonality

A uniform lower bound for \(\eta\) also compares the commutator spread to the quadrance. Put \(\alpha=1+1/n,\ \beta=1-1/n\). Since \(n^{-\sigma}+n^{\sigma-1}\le\alpha\) and \(|n^{-\sigma}-n^{\sigma-1}|\le\beta\), the real and imaginary parts obey
\[
 (1-X_n/\alpha)^2+Y_n^2/\beta^2\le1 .
\]
Completing the square in \(X_n\) gives \(Y_n^2-\tau X_n^2\le\beta^4/(\beta^2+\tau\alpha^2)\) for \(\tau>0\). With \(\tau=2/5\), the two bounds sum to \(5/92+32/95<2/5\). Consequently \(Y_2^2+Y_5^2<\tfrac25(1+X_2^2+X_5^2)\), and
\[
 \frac{\Re(1+u_2^2+u_5^2)}{D}>\frac37,\qquad
 \eta>\frac9{49},\qquad
 \frac9{49}(1-\eta)\le\frac12\|PQ-QP\|_F^2=\eta(1-\eta)\le1-\eta .
\]
Here the Frobenius norm identity uses \([P,Q]^\dagger=-[P,Q]\).

Small commutators can still occur far from the critical line. Fix \(\sigma\ne1/2\) in the strip and take \(t=k\pi/\log 2\). Then \(Y_2=0\). Among \(N+1\) fractional parts of \(j\log5/\log2\), \(0\le j\le N\), two lie in the same one of \(N\) equal intervals. Their index difference \(k\) makes \(|Y_5|\le(4/5)\pi/N\). Irrationality forces these \(k\) to grow without bound as \(N\) increases. Thus the commutator can approach zero with \(\sigma\) fixed. These heights need not be zeta zeros. The [energy gap](#how-large-is-the-gap) avoids this sensitivity to height.

The [numerical check](check_coefficients.py) constructs both \(3\times3\) matrices and compares the squared norm with the trace formula. It gives about \(6.4\times10^{-31}\) at the first sampled zeta zero and \(0.00607\) at the [off-line zero produced by changing the factor at 3](#which-part-needs-a-global-argument). The estimates are illustrative. The exact obstruction is that changing the factor at 3 preserves both deletion multipliers but allows an off-line zero. Proving that **the original zeta zeros force commutation** remains open.

## Two determinant tests

Take \(P=(c_2/c_1,c_5/c_1)\) and \(P^*=\bar P\) in affine coordinates. Write \(J_\epsilon(x,y)\) for the determinant of the [first response to a change in the first point](DENSITY.md#vary-the-first-point) with the second point held fixed. Two distinct tests result.

**One point containing both coefficients.** Ask for a common value of
\[
 J_+(P,P)=\frac1{(1+|P_1|^2+|P_2|^2)^3},
 \qquad
 J_+(P,P^*)=\frac1{(1+P_1^2+P_2^2)^3}.
\]
If the mixed denominator vanishes, the second response does not exist and the test fails. The [Lean proof](RHDefectDensity.lean#L28) cancels only a genuine reciprocal. The [coefficient test](RHDefectDensity.lean#L90) then identifies the match with the raw compact comparison. The [joint result](RHDefectDensity.lean#L115) proves that the match is equivalent to both shifts being self-adjoint, with no choice of a cube root. In ordinary complex notation, equality of the moduli already forces equality in \(|1+P_1^2+P_2^2|\le 1+|P_1|^2+|P_2|^2\). The unit term fixes the phase, so each \(P_j^2\) is nonnegative real. This last explanation concerns complex numbers. The formal proof uses the exact internal comparison.

**One point per prime.** For the [ball markers below](#one-orbit-for-the-two-primes), put \(r_n=1/E_n=1/2-t_n\). For either fixed sign,
\[
 J_\epsilon(x_n,x_n)=(1+\epsilon r_n)^{-3}.
\]
The [marker theorem](RHDefectDensity.lean#L55) equates a match at 2 and 5 on either face with equality of energies, equality of minimum quadrances and a common action preserving both tables. For independent splits these are comparisons between two minima. They need not show either minimum is zero. For common complex powers the strict dependence of the energy on the prime off the line supplies the additional step.

There is a quantitative advantage to the marker test for common powers. Write \(d=\Re\rho-1/2\), \(C=\log(10)\log(5/2)\), \(J_{\pm,n}=J_\pm(x_n,x_n)\), and \(\Delta=r_2-r_5\). Throughout the strip, the [energy gap](#one-comparison-of-two-paired-defects) gives
\[
 \Delta=\frac{E_5-E_2}{E_2 E_5}\ \ge\ \frac{4C}{13}d^2
\]
because \(E_2\le 5/2\) and \(E_5\le 26/5\). Using \(0<r_5\le r_2\le 1/2\), \(r_2\ge2/5\) and \((1+a)^3\ge1+3a\) for \(a\ge0\) gives
\[
 \frac{J_{+,5}}{J_{+,2}}-1
 =\left(1+\frac{\Delta}{1+r_5}\right)^3-1
 \ \ge\ \frac{8C}{13}d^2,\qquad
 \frac{J_{-,2}}{J_{-,5}}-1
 =\left(1+\frac{\Delta}{1-r_2}\right)^3-1
 \ \ge\ \frac{20C}{13}d^2 .
\]
The [exact rational tests](test_continuants.py) compute both determinants from their radial and transverse coefficients and check the bounds in terms of the energy difference. Either estimate is uniform in the height. Both ratios cancel a common multiplicative calibration on the chosen face. The [numerical check](check_coefficients.py) solves for the two columns separately at each marker. It gives gaps below \(10^{-14}\) at the sampled zeta zero and about \(0.06988\) and \(0.20920\) at the off-line zero of the [modified function](#which-part-needs-a-global-argument). The bounds are analytic calculations outside Lean. The numerical checks use double precision.

Both tests are equivalences. Even the [same model](RHDefectDensity.lean#L138) has coefficient triples that pass and others that fail. The question for the actual leading coefficients is why a zeta zero should force the match.

## One transverse reading per prime

Take the [first curvature trace](CURVATURE.md#two-contractions-and-a-weight). Lean [constructs an axis representative](RHMarkerTrace.lean#L25) for each marker, preserving its energy and minimum. Use markers on the same scalar axis, \(x_n=\sqrt{r_n}\,e\), and the same transverse coordinate \(f\) with \(\langle f,f\rangle=1\) and \(\langle f,e\rangle=0\). Here \(r_n=1/E_n\) as above. Put \(D_n=1+\epsilon r_n\).

The rank correction vanishes on \(f\). Hence \(Bf=D_nf\), \(Gf=f/D_n\) and \(g(f,f)=1/D_n\). The [Ricci contraction](RHCurvatureTrace.lean#L53) gives a [unique reading up to equality of rows](RHMarkerTrace.lean#L59),
\[
 T_{\epsilon,n}=\operatorname{Ric}_{x_n}(f,\bar f)=\frac{3\epsilon}{1+\epsilon r_n}.
\]
Hold the original unit fixed. Normalizing \(f\) afresh in the metric at each marker would give the constant \(3\epsilon\) and erase the comparison. In particular, the [scalar curvature](RHCurvatureTrace.lean#L66) is constant on each face and cannot distinguish the two markers.

On either sign, in the same order,
\[
 \boxed{T_{\epsilon,5}-T_{\epsilon,2}
     =\frac{3(r_2-r_5)}{(1+\epsilon r_2)(1+\epsilon r_5)}
     =\frac{3(E_5-E_2)}{(E_2+\epsilon)(E_5+\epsilon)}.}
\]
Lean [clears the denominators](RHMarkerTrace.lean#L102) and proves \(D_2D_5(T_{\epsilon,5}-T_{\epsilon,2})=3(t_5-t_2)\) in the recovered arithmetic, using \(t_5-t_2=r_2-r_5\). The two sign factors cancel. Positivity of the denominators and the [energy identity](RHDefectOrder.lean#L51) give the [same weak order and equality case](RHMarkerTrace.lean#L141) for the readings and the energies. Equality also agrees with the determinant test. The [joint theorem](RHMarkerTrace.lean#L220) constructs these laws, both prime norms and their marker constructions from the datum. The [model](RHMarkerTrace.lean#L229) has no arguments.

**Where the common exponent enters.** Independent splits can give equal readings away from the minimum. Take \(u_2=(1+3i)/2\), \(u_5=(3+4i)/2\) and \(v_n=4\bar u_n/5\). Each product is \(n\), but neither pair is conjugate. Both energies are \(41/20\), both minima are \(1/82\), and the readings are \(123/61\) and \(-41/7\) respectively on the two faces. The [rational tests](test_continuants.py) check this example and both orders of comparison.

For the actual powers at a single \(\rho\), the numerator and denominators are determined by the two paired defects alone. Their gap is nonnegative and independent of height. Equality forces \(\Re\rho=1/2\). On the line the readings are both \(2\) for the compact face and both \(-6\) for the negative face. It would suffice to prove **\(T_{\epsilon,5}\le T_{\epsilon,2}\) at zeta zeros on either face**. The implication from vanishing of zeta to this inequality remains open.

### How large is the gap?

The following real-variable estimate uses the common powers outside Lean. Let \(d=\Re\rho-1/2\), \(C=\log(10)\log(5/2)\) and \(G_\epsilon=T_{\epsilon,5}-T_{\epsilon,2}\). Throughout the strip,
\[
 \boxed{\frac{324}{217}d^2\le G_+\le \frac{4C}{3}d^2,\qquad
        \frac{36}{7}d^2\le G_-\le 12C d^2.}
\]
The constants are sharp as \(\rho\) ranges over the strip. This claim concerns all exponents, without restricting to zeros.

To see this, put \(a_n=4\log^2 n\) and \(F_\epsilon(v)=1/(2\cosh\sqrt v+\epsilon)\). Since \(E_n=2\cosh(2d\log n)\),
\[
 \frac{G_\epsilon}{d^2}
   =3\int_{a_2}^{a_5} -F_\epsilon'(v d^2)\,dv,\qquad
 -F_\epsilon'(x^2)=\frac{\sinh x}{x(2\cosh x+\epsilon)^2}.
\]
The first identity is for \(d\ne0\). The last expression decreases strictly for \(x>0\). Its logarithmic derivative is
\[
 \coth x-\frac1x-\frac{4\sinh x}{2\cosh x+\epsilon}<0,
\]
since \(\coth x-1/x<\tanh x\) follows from \(\sinh x\cosh x>x\), and \(4\cosh x>2\cosh x+\epsilon\). Thus \(G_\epsilon/d^2\) decreases strictly with \(|d|\). At zero its limit is \(12C/(2+\epsilon)^2\). At \(|d|=1/2\) use \(E_2=5/2,\ E_5=26/5\) in the gap formula. These two limits give the displayed constants. At \(d=0\) both gaps vanish directly.

The [numerical check](check_coefficients.py) computes the trace by changing the second point by one transverse unit and tracing the resulting change of the connection. The denominator stays fixed, so this is an exact secant in the algebraic formula. The floating-point samples give zero to displayed precision at the first sampled zeta zero and gaps of about \(0.04579\) and \(0.36225\) at the [modified zero](#which-part-needs-a-global-argument).

## Comparing the two magnitudes

At a zero the two paired leading coefficients suffice. Form
\[
 a_n=n+1+\delta_n,\qquad
 r_n=\frac{2n}{|a_n|^2+|a_n^2-4n|},\qquad n=2,5 .
\]
Indeed, if \(a_n=u+v\) and \(uv=n\), then \(a_n^2-4n=(u-v)^2\). The parallelogram identity gives \(r_n=1/E_n\) with \(E_n=(|u|^2+|v|^2)/n\). There is no choice of a square root. The marker's minimum quadrance is \(t_n=1/2-r_n\).

Move the marker for 2 to the marker for 5. [Both motions exist](RHMarkerTransport.lean#L24). Measure the squared magnitude of the first homogeneous coordinate in each. The values are [independent of the chosen motion for each sign](RHMarkerTransport.lean#L38). By [the diagonal law](RHChartDomain.lean#L39) they are
\[
 p=\frac{1+r_2}{1+r_5},\qquad m=\frac{1-r_2}{1-r_5}.
\]
The [Lean difference identity](RHMarkerFactors.lean#L26) and [order theorem](RHMarkerFactors.lean#L58) give
\[
 \boxed{(p-m)(1-r_5^2)=2(t_5-t_2)},\qquad
 p\le m\iff E_5\le E_2 .
\]
There is no singular case since \(0<r_5\le1/2\). The [joint theorem](RHMarkerTransport.lean#L50) identifies \(p=m\) with \(p=m=1\), equality of energies, a match of the first-response determinants for either sign, and existence of a move on both raw tables. The [common unit argument](AUTOMORPHY.md#why-the-unit-is-forced) uses the two signed forms together. The [return theorem](RHFactorReturn.lean#L51) derives this comparison law from the contact datum. It does not assume the two markers have equal energies. It also does not assert they always do.

### The missing direction at a zero

For a common exponent set \(d=\Re\rho-1/2\). Then \(E_n=2\cosh(2d\log n)\). Thus \(r_2\ge r_5\) and \(p\ge1\ge m\), with both inequalities strict for \(d\ne0\). It would suffice to show **any one** of \(p\le m,\ p\le1,\ m\ge1\) at every nontrivial zeta zero. For these powers each is equivalent to the critical-line conclusion. One cannot assume a common table motion to infer it. The two independent motions exist even for off-line exponents.

The distinction between arbitrary inputs and common powers is essential. For example, take local pairs \((1,2)\) and \((\sqrt{5/2},\sqrt{10})\). Both have energy \(5/2\), so both scales are one and both minima are \(1/10\). Neither minimum vanishes. These choices cannot come from the same exponent.

### The gap determines distance from the line

This is a real-variable argument outside Lean. Put \(G=p-m\) and \(C=\log(10)\log(5/2)\). Over the closed strip,
\[
 \frac{1872}{1085}d^2\le G\le \frac{8C}{3}d^2 .
\]
To see sharpness put \(\epsilon=0\) in the [integral calculation](#how-large-is-the-gap) and omit its factor 3. This gives the strictly decreasing ratio \((r_2-r_5)/d^2\) for increasing \(|d|>0\), from \(C\) in the limit at zero to \(54/65\) at the edge. Meanwhile \(1-r_5^2\) increases from \(3/4\) to \(651/676\). Use \(G=2(r_2-r_5)/(1-r_5^2)\). At zero \(G=0\) directly.

To see that the gap itself increases strictly, take \(u=2|d|\in(0,1]\), \(x=u\log 2,\ y=u\log 5,\ A=-dr_2/du,\ B=-dr_5/du\). Both derivatives with the minus sign are positive. The ratio \(r_5/r_2=\cosh x/\cosh y\) decreases to \(25/52\), as seen by logarithmic differentiation. Since \(y>2x\) and \(\tanh x\le3/5\),
\[
 \frac BA=\frac{\log 5}{\log 2}\frac{r_5}{r_2}\frac{\tanh y}{\tanh x}
 >2\cdot\frac{25}{52}\cdot\frac{25}{17}>\frac43 .
\]
Differentiating \(G/2\) gives numerator
\(B(1+r_5^2-2r_2r_5)-A(1-r_5^2)\) over a positive denominator. The first bracket is \(1-r_2^2+(r_2-r_5)^2\ge3/4\). This proves strict increase. The gap therefore recovers the absolute distance, losing the sign of \(d\) and the height.

The [numerical check](check_coefficients.py) computes the leading coefficients, constructs points of the two radii in different directions and applies two reflections for each sign. At the first sampled zeta zero it measures both squared scales as 1 to ten significant digits. At the [zero of the function modified at 3](#which-part-needs-a-global-argument) it measures \(p\approx1.02277,\ m\approx0.93864\). These calculations illustrate the criterion and its limits.

## One point for both defects

Take the three coefficients at the **same** order and put
\[
  P_\rho=[a:b:c]=[c_1:c_2:c_5], \qquad
  D=|a|^2+|b|^2+|c|^2 .
\]
The entire test is one quadrance in the compact plane. With \(\bar P_\rho\) denoting coordinate conjugation, define
\[
 \boxed{\displaystyle
 Q_\rho=q(P_\rho,\bar P_\rho)
 =1-\frac{|a^2+b^2+c^2|^2}{D^2}
 =\frac{4\big(\Im(b\bar a)^2+\Im(c\bar a)^2+\Im(b\bar c)^2\big)}{D^2}.}
\]
The last identity is the [sum of squared minors](REVERSAL.md#the-size-of-the-discrepancy). A common nonzero change of scale cancels. The first two minors test each deletion against the base and the third compares the deletions with each other. The formula uses neither roots of the local quadratics nor a phase convention for the leading coefficient.

Since \(a\ne 0\), zero quadrance means that the common multiplier \(\bar a/a\) sends \(b,c\) to \(\bar b,\bar c\) as well. Equivalently \(b/a,c/a\) are both real. The [two-frequency argument](#why-two-reality-tests-also-suffice) now gives, for every nontrivial zeta zero including multiple zeros,
\[
  \boxed{\Re\rho=\tfrac12
    \quad\Longleftrightarrow\quad P_\rho=\bar P_\rho
    \quad\Longleftrightarrow\quad Q_\rho=0.}
\]
Thus the analytic question can be posed as equality in the triangle inequality
\[
      |c_1^2+c_2^2+c_5^2|=|c_1|^2+|c_2|^2+|c_5|^2 .
\]
Viewed as points, \(P_{1-\rho}=P_\rho\) follows from reflection of the paired functions. The possible sign from the order of vanishing is common to all three entries. Conjugation gives \(P_{1-\bar\rho}=\bar P_\rho\). The extra equality \(P_{1-\bar\rho}=P_\rho\) is exactly what remains to prove at zeros. A symmetry carrying one point to the other is insufficient. For example \(\operatorname{diag}(1,1,-1)\) preserves both signed forms and takes \([1:1:i]\) to its mirror, yet the compact quadrance between them is \(8/9\).

### What the internal theorem adds

For arbitrary aligned \(a\ne0,b,c\), the [coefficient proof](RHCoefficientRay.lean#L48) constructs unique shifts \(z,t\) by
\[
    za=-2b,\qquad ta=-5c .
\]
The unique compact measurement vanishes exactly when both shifts are self-adjoint. The [joint theorem](RHRayDiamond.lean#L63) constructs the primes of norms 2 and 5, their positive power separation and both routes on the returned tables. With \(A=3+z,\ B=6+t,\ S=A+B,\ T=AB-7\), the result is
\[
  S=S^*,\ T=T^* \quad\Longleftrightarrow\quad Q=0\ \text{or}\ B=A^* .
\]
The exchange alternative is genuine for arbitrary inputs. For \((a,b,c)=(10,10-5i,10+2i)\) one gets \(A=1+i,\ B=1-i,\ S=2,\ T=-5\) and \(Q>0\). Keeping the prime labels in the point separates this example from a fixed ray. The [closed model](RHRayDiamond.lean#L74) requires no assumptions. It proves the law for variable inputs. It supplies no zeta function or identification of its Taylor coefficients.

## One raw kernel comparison

Consider the two coordinates in the affine chart \(a\ne0\). In the ordinary analytic specialization these are
\[
 u=\frac{b}{a}=-\frac{\delta_2(\rho)}2,\qquad
 v=\frac{c}{a}=-\frac{\delta_5(\rho)}5,\qquad P=(u,v).
\]
The single test on the original compact table is
\[
 \boxed{K(P,\bar P)=K(P,P).}
\]
For clarity put \(d=1+|u|^2+|v|^2\), \(h=1+u^2+v^2\). With the pairing linear in its first slot the two entries are \(h^3\) and \(d^3\), in that order. They are **unscaled outputs** at the same first point. A common nonzero change in \(a,b,c\) leaves both entries unchanged.

The [Lean definition](RHCompactLabel.lean#L51) constructs the two coordinates by multiplication against \(a\), reflects them and asks for one value common to the two cells. [The key lemma](RHCompactLabel.lean#L24) works at a represented point and its mirror. Equal cubes imply equal squared norms here because the diagonal base is self-adjoint. This gives unit pair reading, hence zero compact quadrance. Conversely, equal polar columns imply projective proportionality, and the common first homogeneous coordinate \(1\) fixes the scale. [Changing chart](RHCompactLabel.lean#L56) then gives the comparison for any \(a\ne0\).

The [result from the datum](RHCompactLabel.lean#L115) constructs the frame, prime routes and [the two-defect law](RHCompactLabel.lean#L93) together. It proves the following equivalence for the recovered scalars and tables, with both shifts constructed uniquely.
\[
 \boxed{K(P,P^*)=K(P,P)
 \quad\Longleftrightarrow\quad
 \text{the mirror insertion preserves the closed reading}
 \quad\Longleftrightarrow\quad
 \delta_2=\delta_2^*,\ \delta_5=\delta_5^*.}
\]
The [model theorem](RHCompactLabel.lean#L125) has no arguments. The equivalence is universal in the three input coefficients. Both prime-dependent shifts enter one point. The theorem does not produce a zero of a trace with one shared shift. The identification with coefficients of the analytically continued zeta function is outside Lean.

### Why the cube loses no information in this test

The following formulas use ordinary complex arithmetic. In the [cycle calculation](CYCLES.md) the two-edge return through \(P\) from the origin \(O\) is \(1/d\). Inserting the mirror just before returning gives \(h/d^2\). On the locus \(h\ne0\), their ratio is
\[
 R=\frac{\Omega(O,P,\bar P)}{\eta(O,P)}
   =\frac{h}{d},\qquad
 1-\Re R=\frac{2}{d}
 \left[\left(\frac{\Im\delta_2}2\right)^2+
       \left(\frac{\Im\delta_5}5\right)^2\right].
\]
Each prime contributes a square. If \(h=0\), the phase of the inserted walk is undefined and the label test fails. The algebraic formula \(R=h/d\) extends there with value zero.

There is even a test involving only the real part of the mixed **cubic** entry. Let
\[
 M=(\Im u)^2+(\Im v)^2+\big(\Im(u\bar v)\big)^2.
\]
The squared minors give \(d^2-|h|^2=4M\). Taking the difference of cubes of these two squared moduli yields
\[
 2d^3(d^3-\Re h^3)
 =|d^3-h^3|^2+4M(d^4+d^2|h|^2+|h|^4).
\]
In particular \(d^3-\Re h^3\ge 2dM\). Thus
\[
 \Re K(P,\bar P)\ge K(P,P)
 \quad\Longleftrightarrow\quad
 K(P,\bar P)=K(P,P)
 \quad\Longleftrightarrow\quad u,v\in\mathbb R.
\]
No choice of a cube root is needed. The [exact finite checks](test_continuants.py) cover 625 ordered pairs with three different leading coefficients each.

### The weak inequality in Lean

On the normalized chart put \(Y=P^*\). The [weak comparison](RHWeakLabel.lean#L23) asks whether the two mixed labels can equal the doubled original diagonal plus a nonnegative scalar.
\[
 K(P,Y)+K(Y,P)=K(P,P)+K(P,P)+g,\qquad g\ge0.
\]
Its definition includes neither equality of the labels nor self-adjointness of the shifts. The [mirror proof](RHWeakLabel.lean#L32) derives \(K(Y,Y)=K(P,P)\) and uses the [two-point bound](BOUNDS.md) to prove the opposite inequality. A witness for the weak comparison therefore forces equality. The [equivalence](RHWeakLabel.lean#L54) holds for the same coefficient normalization as the raw label test.

[The joint result from the datum](RHDefectBound.lean#L51) and [its model](RHDefectBound.lean#L64) prove
\[
 \Re K(P,P^*)\ge K(P,P)
 \quad\Longleftrightarrow\quad
 \delta_2=\delta_2^*,\quad \delta_5=\delta_5^* .
\]
The proof of this criterion uses the recovered order and the equality case of the determinant bound. The explicit expansion in \(M\) above is a separate complex calculation. Both outcomes occur on the same internal model. For example, the coefficient triple \((1,1,1)\) passes, while \((1,1,i)\) fails. In the latter example the compact diagonal is \(3^3=27\), while the mixed reading is \(1^3=1\).

### Which direction is open

For nonreal \(\rho\) in the strip the [two frequencies](#why-two-reality-tests-also-suffice) make this equality equivalent to \(\Re\rho=1/2\). In fact that calculation applies at every such input, even away from zeros. To prove RH one still needs a property of zeta that forces the reverse inequality \(\Re K(P,\bar P)\ge K(P,P)\) at its zeros. Geometry supplies the opposite bound everywhere, and gives the equality case. The [change at prime 3](#which-part-needs-a-global-argument) leaves both local deletions intact and produces a zero where equality fails.

The [contour calculation](check_coefficients.py) gives \(|1-K(P,\bar P)/K(P,P)|\) about \(2.0\cdot10^{-15}\) at the first sampled zeta zero and \(0.07622\) at the modified zero. It checks both orientations and the cubed ratio separately. These floating point examples illustrate the size of the discrepancy.

## Why exact equality matters

At fixed \(x\ne1/2\) in the strip, take heights \(t_k=2\pi k/\log 2\). The first ratio is real. By the pigeonhole principle there are arbitrarily large positive \(k\) with \(k\log5/\log2\) arbitrarily close to an integer. For example, place the fractional parts of the first \(N+1\) multiples, starting with zero, in \(N\) equal intervals and subtract two in the same interval. Irrationality prevents a bounded list of differences from working for all \(N\). Along this subsequence the second ratio tends to a real value and the quadrance tends to zero. These are test inputs, with no assertion that they are zeros. A small quadrance alone gives no uniform bound on the distance to the line at unrestricted heights.

The [numerical check](check_coefficients.py) samples the coefficients at \(\rho\) and \(1-\bar\rho\) on separate circles and compares their quadrance with the sum of squared minors. At the first sampled zeta zero the latter is below \(10^{-28}\). At the zero of the [modified function](#which-part-needs-a-global-argument) it is about \(0.00304613\). The small value for zeta is an illustration in floating point. The modified function shows why the local deletion laws alone leave the equality unresolved.

## One comparison of two paired defects

There is a way to compare the two leading defects **without measuring either phase separately**. Set \(X=c_1,\ Y_n=c_n\). For \(n=2,5\), form
\[
 B_n=(n+1)X-nY_n,\qquad
 H_n=\frac{|B_n|^2+\left|B_n^2-4nX^2\right|}{2n}.
\]
The second term is an ordinary modulus, taken only once. The same \(X\) is used in both readings. The formula is homogeneous of degree two in a common normalization and has no division by a Taylor coefficient.

Write \(u=n^\rho,\ v=n^{1-\rho}\). The deletion identity gives \(B_n=X(u+v)\). Since \(uv=n\), the discriminant is \(X^2(v-u)^2\). The parallelogram identity now gives
\[
 \begin{aligned}
 H_n
 &=\frac{|X|^2}{2n}\left(|u+v|^2+|v-u|^2\right) \\
 &=\frac{|X|^2}{n}\left(|u|^2+|v|^2\right) \\
 &=|X|^2\left(2+\frac{|v-\bar u|^2}{n}\right) \\
 &=|X|^2\left(n^{2x-1}+n^{1-2x}\right),\qquad x=\Re\rho .
 \end{aligned}
\]
The normalized value \(H_n/|X|^2\) is independent of the height and the orientation. The common weight \(|X|^2\) can still depend on the zero. The excess over the minimum measures how far one local root is from the adjoint of the other. The product of the roots fixes the cross term in that squared distance.

Put \(q=|2x-1|\). The two readings obey
\[
 \boxed{H_5-H_2=|X|^2(5^q-2^q)(1-10^{-q})\ge 0.}
\]
At \(q=0\) both equal \(2|X|^2\). At \(q>0\) both factors on the right are strictly positive. Thus **\(H_5\le H_2\) at every nontrivial zero is equivalent to RH**. The criterion also handles multiple zeros. It uses the ordinary continuations at the two rational primes, with no selection of a local square root or ordering of the two roots. It works for any two distinct primes in increasing order. Here the same recovered frame supplies \(2\) and \(5\).

The gap also gives a quantitative bound. With \(d=x-\tfrac12\),
\[
 H_5-H_2
 =4|X|^2\sinh(d\log 10)\sinh(d\log(5/2))
 \ \ge\ 4|X|^2d^2\log 10\log(5/2).
\]
The equality follows by expanding the two hyperbolic sines, and the bound follows from \(|\sinh t|\ge |t|\) for real \(t\).

### Connection to the local trace interval

At either prime the triangle inequality gives
\[
 |B_n^2|+|4nX^2-B_n^2|\ \ge\ 4n|X|^2.
\]
Equality means that \(B_n^2/(4nX^2)\) belongs to the real segment \([0,1]\), including both endpoints. Equivalently \(B_n/X\) is real and belongs to \([-2\sqrt n,2\sqrt n]\). Subtracting \(n+1\) shows that
\[
 H_n=2|X|^2
 \quad\Longleftrightarrow\quad
 \delta_n(\rho)\in[-(\sqrt n+1)^2,-(\sqrt n-1)^2].
\]
This is exactly the closed interval swept out by the [roots of traces of repeated steps](LOOPS.md#how-restrictive-is-approximation) at that norm, after taking their closure. The comparison \(H_5=H_2\) forces both readings to their lower bound because the two defects use the same \(\rho\). Independent arbitrary readings can have equal excess above the lower bound.

### A global bound that would suffice

Sum over distinct nontrivial zeros with \(|\Im\rho|\le T\), taking the first nonzero coefficients at each. Define
\[
 D(T)=\sum_{\rho}\big(H_5(\rho)-H_2(\rho)\big).
\]
These are finite sums, and \(D(T)\) is nonnegative and nondecreasing. A bound \(\liminf_{T\to\infty}D(T)\le0\) would suffice. A single off-line zero makes every subsequent sum at least its fixed positive contribution. A vanishing **average** would allow such an exception. There is no claim of convergence of an infinite series here.

An even more direct connection to the two faces uses the [one-sided calculation](DELETION.md#before-pairing-the-factors). At each zero, delete on the first factor of \(G_1\) only, or the second factor only. Their respective changes in leading coefficient are \(X/u\) and \(X/v\). After multiplying both changes by the Gaussian prime \(p\) of norm \(n\), the sum of squared norms is
\[
 N(pX/u)+N(pX/v)=H_n .
\]
Thus the paired defect recovers the sum of the two one-sided measurements. This calculation already includes reflection at **each** zero.

### What Lean proves about the inequality

The [Lean discriminant calculation](RHDeletionSkew.lean#L46) gives \((v-u)^2+4n=(u+v)^2\). The [distance proof](RHDeletionSkew.lean#L81) proves the two norm identities and the vanishing test using diagonal and mixed pairings from the recovered geometry. Its [statement](RHDeletionSkew.lean#L71) supplies a real square \(r\) with \(N(u)+N(v)=2n+r\) and \(r=0\) exactly when \(v=u^*\). The [deletion theorem](RHDeletionLaws.lean#L60) identifies this last condition with preservation of both tables by the coefficient action. The equalities are expressed using the geometry's sum, multiplication, norm and equality of rows.

The analytic powers, Taylor coefficients, proof of the proposed upper bound for zeta zeros and bound on \(D(T)\) are outside that Lean proof. Equality of the two scalar readings at a zero still needs justification. The same calculations work at a regular nonzero point if one takes order zero. In particular, the calculation of \(H_5-H_2\) proves the lower bound. **The upper bound is open.** The [change at the prime 3](#which-part-needs-a-global-argument) shows why a proof of that bound must use more than these two deletion identities.

## The two defects as minimum quadrances to one polar

Use the normalized energies \(E_n=H_n/|X|^2\). On the recovered compact plane, use a unit vector on the scalar axis to represent the second coordinate. In ordinary coordinates put
\[
 U_n=(v,\bar u,0),\qquad P=(1,-1,0),\qquad
 P^\perp=\{(c,c,w)\}.
\]
Here \(uv=n\) and \(u+v=B_n/X\). The same \(P\) works for both primes. The [joint theorem from the datum](RHDefectMinimum.lean#L133) constructs the Gaussian primes of norms 2 and 5 and supplies the following law for every admissible split at either norm. The specialized values \(u=n^\rho\), \(v=n^{1-\rho}\) belong to the external calculation.

The [projection identity](RHDefectProjection.lean#L26) computes the component along \(P\). Its squared norm is \(|v-\bar u|^2/2\). The [compact minimum theorem](PROJECTION.md) yields
\[
 \boxed{ t_n=\min_{Z\in P^\perp,\ Z\ne0}q(U_n,Z)
       =\frac{|v-\bar u|^2}{2(|u|^2+|v|^2)}. }
\]
This measures the failure of the two roots to be adjoints. It is independent of their order. The [normalization](RHDefectMinimum.lean#L68) follows since \(|u|^2+|v|^2=2n+|v-\bar u|^2\). In particular
\[
  (1-2t_n)E_n=2,\qquad
  \boxed{E_5-E_2=E_2 E_5(t_5-t_2).}
\]
[Lean proves the difference identity and both directions of the order comparison](RHDefectOrder.lean#L51). The proof uses multiplication and division of squares on the recovered axis. No comparison between the two inputs is a premise.

One can compute the minimum from the paired leading coefficients alone. There is no need to extract either root.
\[
 t_n=\frac12-\frac{2n|X|^2}{|B_n|^2+|B_n^2-4nX^2|}.
\]
For the actual powers the two coordinates of \(U_n\) have the same phase. Up to an overall scalar their ratio is \(n^{1-2\Re\rho}\). Both rays lie on the same side of the diagonal when \(\Re\rho\ne1/2\), and the ray from 5 is farther away. More explicitly, \(0\le t_n<1/2\) and
\[
 t_n=\frac12-\frac{1}{n^{2\Re\rho-1}+n^{1-2\Re\rho}}.
\]
Consequently **the missing inequality is \(t_5\le t_2\) at every nontrivial zeta zero**. The compact minimum theorem compares each point with all points of the polar. It does not compare the two input points with each other. The scalar formula by itself goes in the other direction.

### One orbit for the two primes

The two minima can be read directly on **both** returned tables. For each split \(u_nv_n=n\) the [marker construction](RHDefectOrbit.lean#L27) produces a point \(x_n\) of the open ball with squared radius
\[
 \boxed{b_n=\langle x_n,x_n\rangle=\frac{1}{E_n}
         =\frac12-t_n=\frac{n}{|u_n|^2+|v_n|^2}.}
\]
The proof uses the inverse of the positive energy. The identity \((1-2t_n)E_n=2\) and \(t_n\ge0\) give \(0<b_n\le1/2\). A square root on the recovered axis realizes the point. There is no choice of direction in the test. Any point of that radius gives the same answer.

The [split theorem](RHDefectOrbit.lean#L57) proves that the marker lies on the [frame marker's shell](FRAMES.md#what-actually-moves) of squared radius \(1/2\) precisely when \(v_n=\bar u_n\). Write
\[
 K_n=K(x_n,x_n)=(1+b_n)^3,\qquad
 L_n=L(x_n,x_n)=(1-b_n)^{-3}.
\]
The [orbit theorem](RHDefectOrbit.lean#L75) proves
\[
 \begin{aligned}
 E_2=E_5
 &\iff t_2=t_5\\
 &\iff \text{some action preserving both tables takes }x_2\text{ to }x_5\\
 &\iff \exists c\quad (K_5,L_5)=c(K_2,L_2).
 \end{aligned}
\]
It also proves that **every** such multiplier is \(1\), using [raw scale rigidity](RHRawScale.lean#L98). The [proof from the datum](RHDefectOrbit.lean#L140) constructs the primes, half unit, split laws and this comparison together. The [model](RHDefectOrbit.lean#L149) has no inputs.

One must distinguish two conclusions. Equal minima give a common orbit. They can be positive for unrelated splits. For example, take
\[
 (u_2,v_2)=(1,2),\qquad (u_5,v_5)=((3-i)/2,3+i).
\]
The products are \(2\) and \(5\). Both energies are \(5/2\), both minima are \(1/10\), and both squared radii are \(2/5\). Neither pair consists of adjoints. The [rational tests](test_continuants.py) include this case and compare 625 pairs of squared norms.

For a **shared exponent** \(\rho\), the [coefficient calculation](#one-comparison-of-two-paired-defects) gives \(E_n=n^{2\Re\rho-1}+n^{1-2\Re\rho}\). Now \(E_5>E_2\) unless \(\Re\rho=1/2\). A common orbit forces both markers onto the half shell. In fact, with \(A_n=1-b_n^2\), one scalar records the discrepancy independently of the height,
\[
 \begin{aligned}
 G&=\frac{K_5}{L_5}-\frac{K_2}{L_2}=A_5^3-A_2^3\\
  &=(t_5-t_2)(b_2+b_5)(A_5^2+A_5A_2+A_2^2).
 \end{aligned}
\]
The two factors after \(t_5-t_2\) are strictly positive. This factorization and the analytic powers are external calculations. The [contour check](check_coefficients.py) gives \(G=0\) to working precision at the first sampled zeta zero and \(G\approx0.056727\) at the zero of the [modified function](#which-part-needs-a-global-argument). The numerical check has no certified error bounds.

There is a uniform lower bound throughout the strip. Write \(d=\Re\rho-1/2\). Since \(|2d|\le1\), we have \(2\le E_n\le n+1/n\), so \(E_2E_5\le13\) and \(b_2+b_5\ge 2/5+5/26>1/2\). Also \(A_n\ge3/4\). Using the [energy gap bound](#one-comparison-of-two-paired-defects) after dividing out the leading weight,
\[
  G\ \ge\ \frac{27}{32}\frac{E_5-E_2}{E_2E_5}
  \ \ge\ \frac{27}{104}\log(10)\log(5/2)\,d^2 .
\]
Thus an upper bound on this gap would control distance to the line uniformly in the height. This property uses the two root moduli encoded by the paired coefficients. The [mirror quadrance alone](#why-exact-equality-matters) can become arbitrarily small at fixed nonzero \(d\).

**The missing step is to show that a zeta zero puts the two markers on the same orbit.** Equivalently, it would suffice to force \(K_5L_2\le K_2L_5\) at zeros. The shared exponent gives the opposite inequality everywhere. Applying an action to a point preserves its two labels, but this fact alone does not connect the two prime inputs. The same criterion tests the critical line at regular points as well.

### Two incidence tests for the same gap

There is a way to compare the points directly. Write \(S(a,b,c)=(b,a,c)\), \(W=(0,0,1)\) and use compact quadrance
\[
 q(Y,Z)=1-\frac{|h(Y,Z)|^2}{\|Y\|^2\|Z\|^2}.
\]
For **any** two local splits \(u_nv_n=n\), even without a shared exponent, the minima above satisfy
\[
 \boxed{(t_5-t_2)^2=q(U_5,U_2)\,q(U_5,SU_2).}
\]
Thus equality of minima means that the incidence column of \(U_5\) agrees with that of \(U_2\) or \(SU_2\). A column records which probes are perpendicular to the point. On this coordinate line, one can test agreement with just one probe. For \(U_2\) proportional to \((r_2,1,0)\), use \((1,-r_2,0)\) for the direct test and \((r_2,-1,0)\) for the exchanged test. All these points lie in \(W^\perp\), so the extra perpendicular direction \(W\) is automatic.

To see both the size and the sign, put \(r_n=n/|u_n|^2>0\). Then \(U_n=\bar u_n(r_n,1,0)\). Let \(\nu=\lambda\det\) with \(\lambda\ne0\), and form
\[
 A=\nu(U_5,U_2,W),\qquad B=\nu(U_5,SU_2,W).
\]
After removing their common factor \(\lambda\bar u_5\bar u_2\), the two volumes are \(r_5-r_2\) and \(r_5r_2-1\). Since \(t_n=1/2-r_n/(1+r_n^2)\),
\[
 t_5-t_2
 =\frac{(r_5-r_2)(r_5r_2-1)}{(1+r_5^2)(1+r_2^2)}
 =\frac{A\overline B}{|\lambda|^2\|U_5\|^2\|U_2\|^2}.
\]
The same volume must be used in both factors for its phase to cancel here. Taking the squared modulus gives the boxed formula because the two quadrances have the same denominator \((1+r_5^2)(1+r_2^2)\) and numerators \((r_5-r_2)^2\) and \((r_5r_2-1)^2\). Reversing the roots in either split sends \(r_n\) to \(1/r_n\) and interchanges the two quadrances. Their product needs no ordering of the roots.

With the common powers \(u_n=n^\rho\) and \(v_n=n^{1-\rho}\), put \(d=1-2\Re\rho\). The first test asks for \((5/2)^d=1\), the second for \(10^d=1\). Each forces \(d=0\), when both hold. At \(d=1/2\), for example, the gap is \((\sqrt5-\sqrt2)(\sqrt{10}-1)/18>0\). This is a test input, with no claim that it is a zero.

### A signed test at the common pole

On the original representatives \(U_n=(v_n,\bar u_n,0)\), put \(d_n=\|U_n\|^2=nE_n\).
Since \(u_nv_n=n\), the pairing with \(P\) satisfies
\[
 |h(P,U_n)|^2=|v_n-\bar u_n|^2=d_n-2n.
\]
The [bisector polynomial](BISECTORS.md#comparing-two-foci) therefore reads
\[
 \begin{aligned}
 B_{U_5,U_2}(P)&=(d_5-10)d_2-(d_2-4)d_5\\
               &=2d_5d_2(t_5-t_2)\\
               &=\boxed{20(E_5-E_2)}.
 \end{aligned}
\]
The [signed identity in Lean](RHDefectFrame.lean#L89) gives the factor \(nm+nm\) for arbitrary positive norms \(n,m\) and proves its positivity. Here it is \(\|P\|^2\cdot 2\cdot 5=20\). Rescaling the two representatives multiplies the polynomial by the product of the two squared scale moduli. This preserves its sign and zero set. The factor \(20\) refers to the original representatives.

For the common analytic powers the sign is already determined. The polynomial is nonnegative, strictly positive off the critical line. A proof that it is **nonpositive at each nontrivial zero** would suffice. The finite identity gives no such upper bound.

### One match or both

The [Lean theorem](RHIncidenceProduct.lean#L112) applies to all splits at two positive norms on the recovered scalar axis. It constructs the two attained minima. The [joint theorem from the datum](RHPrimeBisector.lean#L89) supplies the primes, norms, unit, common pole and both tables. Write \(D\) for agreement of the incidence columns of \(U_5,U_2\) and \(E\) for agreement of the columns of \(U_5,SU_2\).

| Incidence test | Exact consequence in both directions |
|---|---|
| \(D\lor E\) | \(t_5=t_2\). The common pole \(P\) lies on the [bisector](BISECTORS.md) of the two points. |
| \(D\land E\) | \(t_5=t_2=0\). Each local split consists of adjoints. |
| \(D\land E\) for the roots recovered from the deletion coefficients | Both actions preserve both tables as central symmetries. Equivalently the [three labels agree](TEN.md) or the three images of [one pair are incident](CONTACT.md). |

The first two rows follow from one [product identity](RHIncidenceProduct.lean#L81) and a test for the fixed points of the exchange. Here is how the calculation avoids selecting phases.

1. [Multiply by the first root](RHDefectFrame.lean#L23). This takes \((v_n,u_n^*)\) to \((n,N(u_n))\). Both coordinates are positive and self-adjoint. In these representatives the compact diagonal is \(E_n\,nN(u_n)\).
2. Denote the representatives at 5 and 2 by \((a,b)\) and \((c,d)\), respectively. Put \(J=(a^2+b^2)(c^2+d^2)\). The [signed calculation](RHDefectGap.lean#L20) gives
   \[
     J(t_5-t_2)=(ad-bc)(ac-bd).
   \]
   [Squaring and cancelling](RHDefectGap.lean#L46) yields the two quadrances on the real representatives. The proof then transports the readings to the original root points. The separate formula with arbitrary \(\lambda\) above illustrates the same cancellation in ordinary coordinates.
3. [Zero compact quadrance](RHCompactColumn.lean#L21) means column agreement. If both matches hold then \(U_2\) and \(SU_2\) agree on incidences. For a real representative \((a,b)\), agreement with \((b,a)\) implies \(a^2=b^2\). The [exchange proof](RHIncidenceProduct.lean#L21) excludes \(a=-b\) using positivity. Consequently \(v_2=u_2^*\) and \(t_2=0\). The first row gives \(t_5=0\) as well. The same proof supplies the converse.
4. The [coefficient theorem](RHPrimeBisector.lean#L51) starts from a nonzero reference and two aligned one-sided deletion coefficients, each distinct from the reference. It constructs their splits, the deletion square and the composite action. [Adjoint roots](RHDeletionNorm.lean#L55) characterize the central actions, which the [common-contact theorem](RHContactProduct.lean#L85) detects jointly. The input contains no coincidence test, ordering of the two minima or assumed return of a deletion action.

The [closed model](RHPrimeBisector.lean#L100) realizes this finite theorem. The [exact examples](test_continuants.py) distinguish all four outcomes for the two incidence tests. Identifying the analytic coefficients with this carrier and deriving even one match from \(\zeta(\rho)=0\) remain open. In ordinary complex coordinates with common powers either match already implies both.

### Two product tests at norm 10

Write \(u=u_2,\ v=v_2,\ x=u_5,\ y=v_5\), so \(uv=2,\ xy=5\). Use \(N(z)=zz^*\) for squared norm. The two ways to pair the roots give
\[
 (a,b)=(xv,yu),\qquad (c,d)=(xu,yv),\qquad ab=cd=10.
\]
Each pair gives an [incidence test](RHCompositePencil.lean#L26). Put its first entry into the [fixed four-point frame](PENCILS.md#an-explicit-reading-for-every-scalar). Check whether the pencil of the four polar lines reads its second entry. The same test works on either signed face.

| Pair | Pencil returns the target exactly when | Corresponding incidence match |
|---|---|---|
| \(xv,yu\) | \(N(xv)=10\) | \(U_5\) agrees with \(U_2\) |
| \(xu,yv\) | \(N(xu)=10\) | \(U_5\) agrees with \(SU_2\) |

The [product proof](RHCompositePencil.lean#L72) uses one projective substitution. Since \(uv=u^*v^*\ne0\), the two representatives \((v,u^*)\) and \((v^*,u)\) have the same incidence column. Comparing with \((y,x^*)\) then gives \(yu=x^*v^*\) in the first test. Comparing directly with \((u^*,v)\) gives \(yv=x^*u^*\) in the second. The [pencil chart](RHCompositePencil.lean#L30) recovers the adjoint and the [product condition](RHSignedTen.lean#L25) converts each test to a squared norm.

The two signed errors
\[
 \alpha=N(xv)-10,\qquad \beta=N(xu)-10
\]
measure the full gap. The [signed product proof](RHSignedTen.lean#L63) gives, on the original representatives,
\[
 \boxed{\alpha\beta=N(x)\,B_{U_5,U_2}(P)=20\,N(x)(E_5-E_2)},\qquad N(x)>0.
\]
These errors are real squared-norm differences. The earlier local shifts \(\delta_2,\delta_5\) can be complex. Reversing an ordering can change the errors, while the normalized gap is unchanged.

To check the factorization, put \(T=N(xv), S=N(xu), L=2N(x), K=10\). The [first two identities](RHNormDifference.lean#L61) and [third identity](RHNormDifference.lean#L87) below follow from multiplicativity of the norm.
\[
 TS=L^2,\qquad T+S=L E_2,\qquad L^2+K^2=LK E_5.
\]
[Expanding the product](RHNormDifference.lean#L26) now gives \( (T-K)(S-K)=LK(E_5-E_2)\). The [factor of two](RHSignedTen.lean#L49) comes from \(2=1+1\) on the recovered axis.

In the [joint result](RHTenPencils.lean#L51) either return is equivalent to equal minima, and both returns are equivalent to two zero minima. For the roots recovered from the two one-sided deletion coefficients, both returns are equivalent to the [common contact at 2, 5 and 10](CONTACT.md) and to both actions preserving both tables as central symmetries. The [forward proof](RHTenPencils.lean#L96) takes only the contact datum and records the result. The [model](RHTenPencils.lean#L107) is closed.

For a small exact example, choose positive rationals \(r,s\) and use \(u=r(1+i),\,x=s(2+i)\) with \(v=2/u,\,y=5/x\). Then
\[
 \alpha=10((s/r)^2-1),\qquad \beta=10((rs)^2-1).
\]

| \(r\) | \(s\) | \(\alpha\) | \(\beta\) | Pencil returns | Sign of \(E_5-E_2\) |
|---|---|---:|---:|---|---|
| 1 | 1 | 0 | 0 | both | zero |
| 2 | 2 | 0 | 150 | mixed | zero |
| 2 | 1/2 | \(-75/8\) | 0 | unmixed | zero |
| 2 | 1 | \(-15/2\) | 30 | neither | negative |
| 2 | 3 | \(25/2\) | 350 | neither | positive |

The [rational tests](test_continuants.py) verify these five rows. They concern algebraic inputs, with no claim that any of them arises at a zeta zero.

For the external powers \(u=2^\rho,\ v=2^{1-\rho},\ x=5^\rho,\ y=5^{1-\rho}\), let \(w=2\Re\rho-1\). The two errors become
\[
 \alpha=10\big((5/2)^w-1\big),\qquad
 \beta=10\big(10^w-1\big).
\]
They vanish together on the critical line. Both are strictly positive to its right and strictly negative to its left. Thus **one return suffices for a common exponent**. The two normalized factors come from the quotient \(5/2\) and the product \(10\). The common-exponent computation applies throughout the strip. It does not force a return at a zero. The missing implication is still that an actual nontrivial zero forces \(\alpha\beta\le0\). The [change at 3](#which-part-needs-a-global-argument) tests the distinction.

### Why a common parameter matters

There is a small exact example on the recovered arithmetic side. Use ordinary Gaussian rational coordinates for illustration.

| \(n\) | \(u\) | \(v\) | \(E_n\) | \(t_n\) |
|---|---|---|---|---|
| 2 | \(3/2\) | \(4/3\) | \(145/72\) | \(1/290\) |
| 5 | \((9-3i)/4\) | \(2+2i/3\) | \(145/72\) | \(1/290\) |

Both products are correct. The two vectors even represent **the same ray** since \(v/\bar u=8/9\) for each. The [exact arithmetic tests](test_continuants.py) check the two nonzero minima. But \(2^{1-2x}=5^{1-2x}=8/9\) has no real solution. The two algebraic splits cannot come from one common exponent. Equality of the minima would force the line for actual simultaneous powers. The shared exponent by itself still allows unequal minima at every off-line input.

The [numerical check](check_coefficients.py) recovers the two roots from the leading coefficients, tries both orders, and checks the projection gap at three points of the polar. For the first sampled zeta zero both minima round to zero. For the function modified at 3 below they are about \(0.008125\) and \(0.041339\). These computations illustrate why a constraint involving the original zeta function is needed. They use floating-point arithmetic and are outside the kernel replay.

## Why two reality tests also suffice

Write \(s=x+it\). Then
\[
 \Im\delta_n(s)=(n^x-n^{1-x})\sin(t\log n).
\]
At \(x=1/2\) both defects are real. If \(x\ne1/2\), one real defect allows every height \(k\pi/\log n\). Two real defects at \(t\ne0\) would require \(t\log2=k\pi\) and \(t\log5=l\pi\) with nonzero integers of the same sign. That forces \(2^{|l|}=5^{|k|}\), which is impossible. There are no real zeros in the open strip, since the [alternating zeta series](https://dlmf.nist.gov/25.2.E3) has positive numerator and negative denominator there.

Consequently
\[
 \boxed{\Re\rho=\tfrac12
 \quad\Longleftrightarrow\quad
 \Im(c_2\overline{c_1})=\Im(c_5\overline{c_1})=0.}
\]
On the line, each ratio is actually \(|1-n^{-\rho}|^2\). Replacing \(1-\rho\) by \(\bar\rho\) in the initial construction would assume the equality we are trying to prove.

## The same test on the diamond

Put \(A=3+\delta_2,\ B=6+\delta_5\), the two one-step readings. The scaled two-step outputs are \(AB-2\) and \(AB-5\). Removing the final offsets gives the same trace \(T=AB-7\) in either order. With \(S=A+B\), the zeta coefficients give
\[
 S=\frac{9c_1-2c_2-5c_5}{c_1},\qquad
 T=\frac{11c_1-12c_2-15c_5+10c_{10}}{c_1}.
\]
These use the two local shifts on the original cells. They do not require identifying a mixed matrix trace with a product of local traces.

If \(S,T\) are real, the polynomial \(u^2-Su+T+7\) has real coefficients. Conjugation either fixes both roots or exchanges them. Exchange really can happen for arbitrary inputs. For example \(A=1+i,\ B=1-i\) give \(S=2,\ T=-5\).

For the analytic specialization, suppose \(0<x<1\) and \(x\ne1/2\). Each reading \(A_n=n^s+n^{1-s}\) satisfies
\[
 \frac{(\Re A_n)^2}{(n^x+n^{1-x})^2}
 +\frac{(\Im A_n)^2}{(n^x-n^{1-x})^2}=1 .
\]
Both semiaxes strictly increase with \(n>1\). For the smaller one write \(a=\max(x,1-x)>b=\min(x,1-x)>0\). Its derivative is \(n^{b-1}(a n^{a-b}-b)>0\). The two ellipses are disjoint and invariant under conjugation, so exchange is impossible. Thus for a nontrivial zeta zero
\[
 \Re\rho=\tfrac12\quad\Longleftrightarrow\quad S,T\in\mathbb R.
\]
This gives a second joint test that can use the summed first readings and the common diamond trace directly.

## Which part needs a global argument?

A check on the logic is to change only the rational prime \(3\). Define
\[
 f(s)=(1-2\cdot3^{-s})\zeta(s),\qquad \widetilde G_1(s)=f(s)f(1-s).
\]
Form \(\widetilde G_2,\widetilde G_5,\widetilde G_{10}\) by exactly the same deletions as above. The functions still have reflection and conjugation symmetry, and all the coefficient identities at \(2,5\) survive. Yet
\[
 s_0=\frac{\log 2+2\pi i}{\log 3}
\]
is a zero of \(\widetilde G_1\) in the open strip, strictly to the right of the line because \(4>3\). The two defects cannot both be real there. This is a different function with a changed Euler factor. It shows that the two deletion identities and the global reflection of a pair, taken alone, cannot prove the phase conditions. The actual zeta function has additional structure which this modification changes.

### Keeping positive coefficients and a reflection law

One can require more. Put \(w=27^{-s}\) and take
\[
 P(s)=(1+3w)(1+9w)=1+12w+27w^2,\qquad F(s)=P(s)\zeta(s).
\]
Its Dirichlet coefficient at \(n\) is \(1+12[27\mid n]+27[729\mid n]\). These are positive integers, normalized at one and multiplicative on coprime inputs, since only the exponent of \(3\) matters. Complete multiplicativity fails already at \(3\cdot9\). Deletion at \(2\) and \(5\) commutes with multiplication by \(P\).

Writing \(\Lambda\) for the usual reflection-symmetric completion of zeta, the function
\[
 27^{s-1/2}P(s)\Lambda(s)
\]
is invariant under \(s\mapsto1-s\). Indeed \(27^{s-1/2}P(s)=(27^s+12+27^{1-s})/\sqrt{27}\). The scale of the completion has changed. This is a factor of \(27^s\) up to a constant, equivalent to changing the conductor from \(1\) to \(729\).

Take \(\rho=1/3+i\pi/\log 27\). Then \(27^{-\rho}=-1/3\) and \(27^{-(1-\rho)}=-1/9\). Both correcting polynomials have simple zeros there. The paired order for \(F(s)F(1-s)\) is \(2+2\operatorname{ord}_\rho\zeta\), even without knowing whether zeta vanishes there. Yet for \(n=2,5\)
\[
  \Im\delta_n(\rho)=(n^{1/3}-n^{2/3})
                   \sin(\pi\log n/\log27)<0 .
\]
Thus the compact inequality is strict in the geometric direction. The example retains positivity, reflection after the scale change and even paired order. It changes the original Euler factor at \(3\) and the original scale, so it makes no claim against RH.

### Any finite set of deletion tests

In fact, fix a finite set of rational primes to keep and **any** nonreal point \(\rho=x+it\) of the open strip. An extra Euler numerator at one other prime can create a zero there while keeping all the specified deletion ratios, even as analytic functions near the zero.

Choose a prime \(p\) outside the set with \(t\log p\notin2\pi\mathbb Z\). At most one prime is excluded by this last condition, since two would give an equality of positive powers of distinct primes. Let \(\theta\in(0,\pi]\) be the distance of \(t\log p\) to \(2\pi\mathbb Z\). For \(k=\lceil\pi/(2\theta)\rceil\), one has \(\pi/2\le k\theta\le\pi\). Set \(q=p^k\). Then \(\cos(t\log q)\le0\).

With multiplicities, let \(A=(\rho,\bar\rho,1-\rho,1-\bar\rho)\) and put
\[
 P_\rho(s)=\prod_{\alpha\in A}(1-q^{\alpha-s}).
\]
The conjugate factors with real part \(b\) multiply to
\(1-2q^b\cos(t\log q)\,q^{-s}+q^{2b}q^{-2s}\).
Thus the polynomial coefficients are nonnegative and those of \(P_\rho\zeta\) are positive real numbers. Reflection permutes the four exponents and their sum is two, so
\(P_\rho(1-s)=q^{4s-2}P_\rho(s)\).
The correcting multiplier \(q^{2s-1}P_\rho(s)\) is reflection invariant.

For every deletion supported on the fixed set, both paired functions acquire exactly the same factor \(P_\rho(s)P_\rho(1-s)\). It cancels in their quotient by continuation, preserving every Taylor coefficient of that quotient. The new point is a zero by construction. This rules out inferring criticality from the retained deletion laws, positivity and a reflection law with free scale alone. A proof can still use information specific to zeta, including its fixed completion or constraints involving all primes.

### Exactly which scale a finite correction requires

There is a converse within this class of changes. Let \(R(s)=\sum_{n=1}^N a_n n^{-s}\) with \(a_1=1\), \(a_N\ne0\). Ask that \(B^{s-1/2}R(s)\Lambda(s)\) have the same reflection law as \(\Lambda\), with \(B>0\). Cancelling the common meromorphic factor away from its zeros and continuing gives
\[
 R(s)=B^{1-2s}R(1-s).
\]
As real \(s\) tends to \(+\infty\), the left side tends to one. The right side is asymptotic to \((Ba_N/N)(N/B^2)^s\). Consequently
\[
 \boxed{B^2=N,\qquad a_N=\sqrt N.}
\]
In fact the support must consist of divisors of \(N\) and \(a_{N/n}=\sqrt N\,a_n/n\) for each divisor \(n\). Substitute \(B=\sqrt N\) and compare the bases \(n\) on the left with \(N/n\) on the right. A finite sum of distinct positive bases raised to \(-s\) determines its coefficients uniquely, by multiplying by the smallest base to the power \(s\), taking the limit and repeating. The divisor and coefficient conditions also suffice by substitution.

For the example above \(N=729\), so \(B=27\) is forced. **At the original scale \(B=1\), the only normalized finite Dirichlet polynomial correction is \(R=1\).** This excludes the entire family of modifications just constructed. It proves no assertion about the location of zeros of the unchanged function. Identifying this analytic scale with preservation of the recovered kernel unit would require a separate theorem.

### Numerical illustration

Run `python3 -B check_coefficients.py` for a [double precision check](check_coefficients.py). It starts at \(0.46+14.1i\) and uses Newton iteration on the [alternating series](https://dlmf.nist.gov/25.2.E3) without constraining the real part. It then samples each paired function on a circle and extracts the coefficients by discrete Cauchy integration. The table divides all three readings by \(|X|^2\).

| Paired function | Order used | \(H_2/\lvert X\rvert^2\) | \(H_5/\lvert X\rvert^2\) | Gap |
|---|---:|---:|---:|---:|
| Zeta near \(0.5+14.134725142i\) | 2 | 2.000000 | 2.000000 | 0.000000 |
| Squared base with the same two multipliers | 4 | 2.000000 | 2.000000 | 0.000000 |
| Modified at \(3\), near \(s_0\) | 1 | 2.033035 | 2.180262 | 0.147226 |
| Same modification, near \(1-s_0\) | 1 | 2.033035 | 2.180262 | 0.147226 |
| Positive coefficients at \(3\), near \(1/3+i\pi/\log27\) | 2 | 2.053622 | 2.294779 | 0.241158 |

The second row changes the order of the input while keeping one copy of each local multiplier. The off-line examples are zeros of the two modified functions. Measuring the four compact entries on two separate contours gives the loss \((K_{xx}+K_{yy}-K_{xy}-K_{yx})/K_{xx}\) near \(0.658784\) in the last example and below \(10^{-14}\) in magnitude in the first two. The sampled coefficients have no certified error bounds.

## What Lean supplies

The [finite tests](test_continuants.py) check the positive correction at three and its deletions through index 7,290. They also check the squared distance, the discriminant including coincident roots, the two one-sided readings, changes of common normalization and the factorization of the excess. These tests use exact small Gaussian integers and rational comparisons.

The [joint proof](RHJointDefect.lean#L40) is included in [the trace laws](RHTraceLaws.lean#L29) inside the [result from the datum](RHReturn.lean#L127). It works in either orientation.

- The [first prime](RHUnits.lean#L151) and [second construction](RHPrimeFive.lean#L53) supply \(1+i\) and \(2+i\) with norms \(2\) and \(5\) in a single frame. The proof [excludes nonunit factorizations of five](RHPrimeFive.lean#L19) in the recovered counts.
- [No positive powers coincide](RHTwoFive.lean#L23). The prime \(1+i\) divides \(2\) and hence \(4\). Divisibility of \(5\) would imply divisibility of the unit. Euclid's lemma propagates this exclusion to every positive power of \(5\). The [power relation](RHTwoFive.lean#L18) uses multiplication alone.
- At one norm, [reality of the defect](RHDefectPair.lean#L51) means the two local roots are both real or conjugate. For the two-step comparison, [Lean proves the exact alternative](RHDefectPair.lean#L61) between individual reality and exchange. Both orders are realized on the same tables, for arbitrary aligned local shifts.

The complex powers, logarithms, Taylor coefficients, and ellipse argument above are external calculations. Lean does not identify the analytic coefficients with points in its own scalar system. Even in ordinary complex analysis, deleting finitely many Euler factors preserves the zero and its order for every point of the strip at which the function vanishes. This fact alone gives no phase alignment of the coefficients. A sufficient remaining result is that the two coefficient ratios are real at every such zero, derived independently of criticality.
