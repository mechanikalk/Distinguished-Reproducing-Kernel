# Intersections and signed totals at adjacent powers of two

The [general BSD equality](../bsd-general/BUClaim.lean) is open. The new result separates two effects that occur at the **same** pair of thresholds. Rational point families can have identical intersections there, while the difference of the two signed slices still carries every later growth test. The distinction already occurs at 2 and 4.

The [general theorem](BMoReturn.lean) starts from the three original clauses of `polar_select`. It includes the [earlier result on stopped multiplicities](../bsd-saturation/BSzReturn.lean). All the formulas below use the notation of ordinary integers to describe proofs on the recovered rows.

## What an independent direction must change

Write $P_t$ for the live rational abscissas whose reduced denominators are divisible by $t$, with $t=2^{s+1}$. For a family $C$ write $C_t=C\cap P_t$. These are the [intersections used in Lean](BMoMeetLayer.lean).

Fix a closed $C$, a point $x$, and its line closure $E=\operatorname{span}(C,x)$. The [free extension test](BMoMeet.lean) is exactly the conjunction of two requirements.

1. $C_t\subsetneq E_t$.
2. For **every** closed $H$ with $C\subsetneq H\subseteq E$, some closed $I$ between $C$ and $H$ satisfies
   $C_t\subsetneq I_t\subsetneq H_t$.

The same $t$ serves throughout. For the forward direction choose a new point of $H$ and use [reachability](../bsd-intersections/BInReach.lean) to move to a free representative $z$ in $P_t$. Make a strict descent inside its span, then move the new choice to $P_t$ again. Its closure supplies $I$, and $z$ still witnesses strictness above $I$. Conversely the two witnesses in the intersections also witness both original strict inclusions. The proof uses the actual predecessor $C$ in the chain, even when it already has representatives at every threshold.

If two closed families share a point in $P_d\setminus P_{2d}$ for even $d$, [inclusion and strict inclusion](BMoMeetLayer.lean) at $d$ are each equivalent to their counterparts at $2d$. A chord through the shared point carries a missing witness into the deeper layer. Reversing the chord prevents it from becoming a member of the other family.

There is also a case where the two thresholds agree on **every** point. [bmo_same](BMoSame.lean) proves $P_{2r^2}=P_{4r^2}$ for positive $r$. The denominator calculation supplies a rational square after multiplication by an odd factor. If the clearing factor at $2r^2$ were odd, cancelling $r^2$ would give a rational square equal to twice an odd number. The remaining possibility supplies the next factor of two. No shared witness in the set difference exists in this case.

## What the difference of two slices measures

Use the original masked coefficient row $F$ on the same equation and the full divisor scan $D$. Put $H=D^i F$, $G=DH$, $d=2^s$ and $t=2d$. A slice $S_a$ retains $G(ab)$ at positions $ab$ with $b$ odd and puts zero elsewhere. Both slices use exclusion mask $t$. Let $U_c$ move the entry at $m$ to $cm$ and fill the other positions with zero.

[The difference](BMoGap.lean) is formed from $G$ alone. [Its evaluation](BMoRead.lean) gives

$$
\Delta_d G=S_t-U_2 S_d=H(t)\,U_t G_{\rm odd}.
$$

Indeed the two values at $tb$ are $G(t)G(b)$ and $G(d)G(b)$ for odd $b$. The [prime power divisor identity](../bsd-removal/BVPower.lean) gives $G(t)-G(d)=H(t)$. The value of the difference at $t$ is therefore precisely $H(t)$. At $d=1$ the multiplier is $i$, since the mask omits two. This is an exact count of earlier passes on any equation.

Write $M_R(N)=\sum_{m=1}^N(N+1-m)R(m)$ for the signed double total. At **every** endpoint,

$$
M_{\Delta_d G}(N)=H(t)\sum_{\substack{b\ {\rm odd}\\tb\le N}}(N+1-tb)\,G(b).
$$

* When $i=0$, $H(t)=0$ and the entire difference vanishes.
* When $i>0$, $H(t)>0$. For every further depth $j$, [bmo_read](BMoRead.lean) proves
  $\mathrm{BOFades}(\Delta_d G,j)\iff\mathrm{BOFades}(F,i+1+j)$.
  This uses the exact spaced copy and the reversible exclusion of the primes of $t$.

[The two conclusions together](BMoSame.lean) give a check on interpreting the multiplier as an independent direction. At $d=2$, $t=4$, every family has the same intersection at both thresholds. Nonetheless the difference has a positive entry at 4 after every pass from the second onward. Its later signed entries can have either sign. For example, on $y^2=x^3+8$ at $i=1$ the entries at 4, 12 and 28 are $1,2,-2$. The double totals at 244 and 245 are $3520$ and $3536$. These values come from the [finite calculations](test_examples.py).

[The exact remaining comparison](BMoBridge.lean) keeps any one such pair fixed for all equations and depths. The original `BUBSD` is equivalent to the following universal assertion. The initial row passes the test $M_F(N)=o(N^2)$. At each successor depth $i+1$, an $i$-step chain with a free extension detected in the intersections exists exactly when $M_{\Delta_d G}(N)=o(N^2)$ for $i>0$. At $i=0$ the test uses $M_G$ itself. This equivalence preserves the first pass and the initial test. It leaves the universal assertion to prove.

## The cost of removing multiplicity too early

A single nonnegative contribution has a precise effect on later tests. If $R$ is nonnegative and $R(d)>0$, its divisor scan is at least one on every multiple of $d$. [Counting those multiples](BMoLossStride.lean) and [summing the resulting bound](BMoLossSquare.lean) gives

$$
N^2\le 4d\,M_{DR}(N)\qquad (N\ge 4d).
$$

Each full pass retains the entry at $d$ among its summands. Consequently, if $G$ passes at depth $j>0$, [the remainder](BMoLoss.lean) satisfies $8d\,M_{D^j(G-R)}(N)\le -N^2$ at every sufficiently large $N$. The multiplier can be fixed before choosing $j$. The cutoff can depend on $j$.

Two consequences apply to the original row, its active slices and the aligned differences.

* [bmo_ordered](BMoOrdered.lean) shows that two rows passing at a common positive depth and ordered pointwise agree at every positive index. A proposed change of multiplicity that only increases entries cannot preserve that test unless all entries remain equal.
* For the [stopped contribution](../bsd-saturation/README.md) $J_s$ the first occupied index is $2^s$. Subtracting $J_s$ after $j$ successful passes leaves a subquadratic double total. Subtracting it before the passes forces a negative contribution of quadratic size, with multiplier $8\cdot2^s$. [bmo_law](BMoLaw.lean) compares both orders of operation.

## The opposite sign at earlier endpoints

Assume $M_{DG}(N)=o(N^2)$. Fix a positive integer $K$, a magnification $m>0$, a constant $c$, an endpoint cutoff $d$ and a separation factor $r>0$. [bmo_far](BMoFar.lean) shows that any sufficiently late violation $\sigma m M_G(N)>N^2$, with $\sigma=1$ or $-1$, forces some $a>d$ with $ra\le N$ and

$$
y=-\sigma m M_G(a)>0,\qquad y^K> c\,a^{2K-1}.
$$

For $K=1$ this gives the [linear bound](../bsd-descent/README.md). Larger $K$ give every exponent $2-1/K$. Thus [one fixed sign with any such power saving](BMoDown.lean) suffices to deduce $M_G(N)=o(N^2)$. The implication also transfers from an arbitrary fixed nonzero slice to the original layer. The datum has yet to supply such a bound in general.

The estimate uses integer powers throughout. In the absence of an earlier violation, [interpolation](BMoAt.lean) bounds each retained spacing $a$ by a nonnegative charge $x$ with $a^{K-1}x^K\le h=cN^{2K-1}$. Suppose $S$ bounds the previous sum and $q$ spacings were retained. The [inductive bound](BMoStep.lean) is $S^K\le qK^K h$. Put $T=S+x$. The difference of powers is at most $KxT^{K-1}$. If $T\le Kax$ the increment costs at most $K^K h$. Otherwise $(a-1)T^K\le aS^K$, and $q\le a-1$ gives the same bound at $q+1$. [The scan](BMoCost.lean) applies this at the actual retained spacings. The [sparse count](BMoBudget.lean) absorbs $2^K K^K c$, so the remaining cost fits in half the original square bound. [The signed split](BMoSwing.lean) supplies the contradiction.

## Verification

Run from the parent directory.

~~~sh
python3 -B bsd-moments/check_moments.py --build
python3 -B bsd-moments/check_moments.py --replay
python3 -B bsd-moments/check_moments.py --inventory
python3 -B bsd-moments/test_moments.py -v
python3 -B bsd-moments/test_examples.py -v
~~~

The only direct import outside this package is [BSzReturn](../bsd-saturation/BSzReturn.lean). The [checker](check_moments.py) pins the inherited sources and proof records and checks separation of the growth and independence arguments. The [closed model](BMoModel.lean) instantiates the same general theorem. The [evidence tests](test_moments.py) challenge the binder domains, dependencies, statements and proof records. The [arithmetic tests](test_examples.py) use finite calculations only. No test data are passed to Lean.

The [fresh replay](../verification/bsd-moments/replay.txt#L4992) compiled 1,199 sources, including 25 new modules. One object write for `BDCenter.lean` was discarded and repeated under the guard. All 59 new theorems and 16 definitions reported no axioms. The kernel matched the three input domains to `polar_select`, replayed 9,691 declarations including the closed model and rejected a corrupted proof of `bmo_return`. The directions, views and selection files matched commit `4fe8bb34e` byte for byte.

The [inventory](../verification/bsd-moments/summary.json) records 6,439 declarations and 5,144 theorems in the general proof without Lean natural numbers or the field model. Its inherited dependencies include 82 host declarations, 14 project primitives and 13 generated recursors. Lean supplies types, propositions, binding, predicate quantification, reduction and kernel checking. Elimination of those dependencies remains open.

All 632 tests passed, including 10 finite calculations, 6 evidence tests, 475 earlier BSD tests, 7 datum lock tests and 134 thermodynamics tests.
