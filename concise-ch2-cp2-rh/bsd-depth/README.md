# Where the two readings agree

Take a row $x$ on the recovered axis and its complement $y$, so $x+y=1$. Does each diagonal entry agree with the diagonal entry at the unit? [BDKeep](BDKeep.lean) lets either face of the solution answer independently for each row. The definition uses just the two tables and the unit.

[bd_both](BDKeep.lean) proves that both entries agree exactly when $xy=1$. To see the nontrivial direction, let $A,B$ be the adjoints of $x,y$. The two answers say $xA=yB=1$. Also $A+B=1$. Expand $x(A+B)$ and $(x+y)B$. Both give $1+xB$, so $x=B$. This recovers the [complementary reciprocal pair](../RHSixUnit.lean) already constructed in the RH work.

[bd_return](BDReturn.lean) starts at the unchanged [three datum conditions](../polarization/RHPolarSelection.lean#L46). It gives the pair, the cubic, the prime of norm two and an actual order of its columns. [BDLaw](BDLaw.lean) fixes one graph for each such order before varying $x$. All equalities here mean agreement of rows.

## A simple zero in the original parameter

Read two quantities from the complementary rows, $u=xy$ and $z=(x-y)^2$. The [RH Casimir](BDRead.lean) is $-4u$, so $z=1-4u$. The [measured trace at the selected prime](BDTrace.lean) is

$$
T(x) = 3+z = 4(1-xy).
$$

Thus the two diagonal agreements pick out the trace zero. [BDRoots](BDRoots.lean) shows that exactly two rows occur, exchanged by complement and adjoint. Each lies on the internal critical line. In ordinary complex coordinates they are $(1\pm i\sqrt{3})/2$. Their product is one and their common squared difference is $-3$. Doubling a row gives a point with ordinate zero on $Y^2=X^3+8$ outside the unit field exactly when the trace has a simple zero. Indeed $2x=1+(x-y)$, and the factorization in [BSDCubic](../bsd/BSDCubic.lean) separates these two abscissas from $-2$.

For a change $d$ at one of the roots, the [exact expansion](BDExpansion.lean) is

$$
T(x+d) = d\big(4(x-y)+4d\big).
$$

This follows by [factoring the product difference](BDFactor.lean) for two complementary pairs. [bd_unique](BDUnique.lean) uses the values at changes one and two to recover *both* coefficients from any proposed expansion of this form. The first coefficient is nonzero and reverses sign under exchange. The earlier [order test](../bsd/BSDOrder.lean) uses the variable $z$, whose first coefficient is one. The new calculation checks the order after returning to $x$.

[bd_signed](BDSigned.lean) gives the identification on the same graph. Let $ih=x-y$. For arbitrary proposed coefficients $m,J$, the measured trace satisfies $T(x+d)=d(m+Jd)$ at every change **if and only if** the Gram observation at $h$ has rank one, $m=4ih$, and $J=4$. The rank test is the existing comparison of diagonal entries and minors. The expansion definition contains no rank assumption. The [two-sign observation](../bsd-identity/README.md) measures a different dimension.

## What the prime columns determine

The [paper's local factors](../../papers/bsd-compact-dual/tex/main.tex#L356) suggest a second question. Can we use this same displacement at every prime as the curve's Frobenius data? For a prime of norm $N$ the trace is $c=1+N+z$. Shift the diagonal of its columns by $v$ and read their area $P_z(v)$. The existing [area identity](../bsd-identity/BIEuler.lean) and [unit shift](BDCenter.lean) give

$$
P_z(v)=N-cv+v^2,\qquad P_z(1)=-z,\qquad
P_z(v)-P_z(1)=(v-1)(v+1-c).
$$

[BDRange](BDRange.lean) covers every prime and exhibits orders, traces and both area readings. If we retain $z=-3$, [the readings](BDBound.lean) are $P_z(1)=3$ and $P_z(2)=8-N$. For $N>8$ the second is negative. If conjugate roots had sum $c$ and product $N$, [the same area](BDNorm.lean) would be the squared norm of a root shifted by two. This excludes such roots. [bd_primes](BDPrimes.lean) supplies prime norms beyond every count bound by taking a prime divisor of $M^2+1$ for a common multiple $M$ of the live counts through the bound.

For the usual good prime factor of the [paper](https://zenodo.org/records/20807682), put $v=p^{1-s}$. Then $pL_p(E,s)^{-1}=p-a_p v+v^2$. Matching this polynomial would force $z=a_p-p-1=-\#E(\mathbf F_p)$. The unit shift determines the displacement uniquely. At $p=5$ the cubic has $(1,2),(1,3),(2,1),(2,4),(3,0)$ and the point at infinity. This gives $z=-6$. At $p=13$ it gives $z=-16$. These ordinary coordinate counts are [separate tests](test_depth.py). The Lean obstruction uses only the shifted areas and conjugation.

The internal identification is exact. Reusing one displacement unchanged across the good primes fails this test. The paper's scalar $v$, the row $x$ and the product $xy$ play different roles. The [classical question](../bsd/IDENTIFICATION.md#what-would-a-change-of-language-have-to-preserve) still requires the free rational rank and the central order of the global L-function. Neither the collection of local polynomials nor its analytic continuation is assumed by the general proof.

## Verification

[check_depth.py](check_depth.py) pins the [chord proof](../verification/bsd-match/summary.json) and checks the public input, transitive dependencies and separation of measurements. [bd_model](BDModel.lean) applies the general theorem to the inherited closed witness. The [tests](test_depth.py) use exact rational pairs in $\mathbf Q(\sqrt{-3})$, count points independently and try alterations of the saved proof data.

~~~sh
python3 -B bsd-depth/check_depth.py --replay
python3 -B bsd-depth/check_depth.py --inventory
python3 -B bsd-depth/test_depth.py
~~~

The [fresh replay](../verification/bsd-depth/replay.txt#L2417) compiled 496 source modules, including 18 here. All 30 new theorems and seven definitions reported no axioms. The guard discarded one output of BIGram after object creation and its retry passed. All three binder domains matched the original input and a corrupted public proof was rejected. The independent kernel checked 4,543 declarations including 3,672 theorems without Lean natural numbers or the field model. With the closed example the [kernel record](../verification/bsd-depth/kernel.json.gz) contains 7,795 declarations and 6,113 theorem statements. The [inventory](../verification/bsd-depth/summary.json) retains 82 host declarations and 14 project primitives. The inventory comparison, nine tests here and 289 earlier regression tests passed.
