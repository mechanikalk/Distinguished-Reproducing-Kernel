# What can a signed total say about independent points?

[The internal BSD equality](../bsd-general/BUClaim.lean#L26) remains open. [The new proof](BQrReturn.lean#L134) starts from the original input of [polar_select](../polarization/RHPolarSelection.lean#L46). The [conclusion](BQrReturn.lean#L26) applies to every nonsingular short integral equation and every divisor depth. The [closed example](BQrModel.lean#L21) instantiates it.

* [bqr_collect](BQrCollect.lean#L24) identifies independence by exact reproduction of signed sums using one fixed span and set of marked pairs. Each enlargement must still be free over its predecessors.
* [bqr_bound](BQrBound.lean#L26) and [bqr_next](BQrNext.lean#L25) show how much of the next growth test we can settle **if the current layer fades**. All spacings indexed by primes above the square root can then be removed together. The remaining spacings still require a growth proof.

## Start at one index

Fix the original coefficient $F=\mathrm{BUCoeff}(A,B,h)$ at its [own mask](../bsd-general/BUMask.lean#L25). Let $D$ be the [divisor scan](../bsd-order/BOScan.lean#L52) and $G=D^iF$ its current layer. In ordinary notation for the existing row operations,

$$
T_G(n)=\sum_{k=1}^n (n+1-k)G(k),\qquad
A_d(n)=\sum_{m\ge1,\ dm\le n}(n+1-dm)G(m).
$$

These are **BOTotal** and **BKAt**. Fix a positive $r$. The view with first image $r$ [returns](BQrReturn.lean#L101) the square $r^2$. For every $n\le r^2$, each positive index $k\le n$ is either built entirely from primes through $r$, or has the form $pm$ with $p>r$ prime and $m\le r$. In the latter case [the prime is unique and occurs only once](BQrPrime.lean#L43). Two factors greater than $r$ would already exceed the returned square. With $r=10$, $77=7\cdot11$ contributes $G(11)G(7)$ once. The index $66=2\cdot3\cdot11$ also contributes once. At $100$, the indices $11^2$ and $11\cdot13$ have yet to enter.

The proof uses [a common multiple](BQrCover.lean#L18) to enumerate the small primes. [bqr_inside, bqr_weight and bqr_rest](BQrRemove.lean#L40) remove it from the comparisons. They keep the actual scan values. After $r$ is specified there is no further choice of which primes to use.

## Read the four equalities together

Let $S_r(n)$ be the part of $T_G(n)$ supported on indices with all prime factors at most $r$, including $1$. Write $L_W(n)=\sum_{r<p\le n} W(p) A_p(n)$ over primes only. The same $G$ is used inside $A_p$ for every weight $W$. Put $C(p)=p-G(p)$, the [prime value](../bsd-affine/BLPrime.lean#L33) of [BLWeight](../bsd-affine/BLWeight.lean#L20), and $I(p)=p$. The four identities in [BQrResult](BQrReturn.lean#L51) are

$$
\begin{aligned}
T_G(n)&=S_r(n)+L_G(n),\\
L_G(n)&=L_F(n)+iL_1(n),\\
L_G(n)+L_C(n)&=L_I(n),\\
T_{DG}(n)&=L_1(n)+R_r(n).
\end{aligned}
$$

[The first](BQrFold.lean#L21) uses the unique large prime in each index counted by the outer sum. [The second](BQrIncrement.lean#L50) uses $G(p)=F(p)+i$ at a prime. [The third](BQrBalance.lean#L51) reads the complementary weight. [The fourth](BQrPass.lean#L21) uses the same $L_1$ again in the next divisor pass. Here $R_r$ sums $A_d$ over all $d\le n$ except primes above $r$. It includes the unit, small primes and **every composite spacing**, including $77$ when $r=10$ and $n=100$. The condition defining $R_r$ applies to the spacing $d$. The condition defining $S_r$ applies to every prime of the index $k$.

For $y^2=x^3-x+1$, depth one, $r=10$ and $n=100$, [direct summation](readings.py) gives

$$
-80=-374+294,\quad
294=-1591+1885,\quad
294+55437=55731,\quad
8141=1885+6256.
$$

The identities include primes dividing the omission mask. The interpretation of $C(p)$ as a count of remaining cells below applies at sufficiently late primes.

## Which conjunction certifies independence?

[bqr_marks](BQrMarks.lean#L21) asks for one span and one set of rational pairs, fixed **before** varying the prime. At every sufficiently late $r$ and every $r<p\le r^2$ the marks must have a [BGdPath](../bsd-grids/BGdPath.lean#L21) on the actual grid, the prime must miss $h$, and the remaining affine cells must number $C(p)$. Each step of the path has to pass [BUFree](../bsd-general/BUSpan.lean#L41) relative to the span reached so far. The theorem fixes the final span and marks. It does not assert uniqueness of the order.

[bqr_collect](BQrCollect.lean#L24) removes the requirement of individual count agreement. Use the remaining cells as weights, with the same path and mask tests at each prime. Ask whether this reproduces $L_C(n)$ for **every prefix** $n\le r^2$ of every sufficiently late square. This condition is equivalent to independence at depth $i$.

The converse isolates any tested prime $p$ by taking $r'=p-1$ and $n=p$. This is still a late window, since $r'\ge r$ and $p\le r^2\le (r')^2$. Every earlier term vanishes and $A_p(p)=G(1)=1$. [bqr_first](BQrFirst.lean#L21) recovers the count. [bqr_room](BQrRoom.lean#L22) supplies an eligible prime beyond any proposed cutoff. [bqr_rank](BQrRank.lean#L58) uses its actual grid to recover the independent selection.

The path requirement matters. [bv_example](../bsd-removal/BVOrigin.lean#L49) proves that on $y^2=x^3+Ax$ for nonzero $A$, marking only $(0,0)$ fits depth one but can never be an independent selection. On $y^2=x^3-x$ at $r=10$, deleting that cell and summing the remaining counts against $A_p(100)$ gives $53610$, exactly $L_C(100)$ at depth one. This illustrates the failure of that particular mark. It gives no conclusion about every other possible selection.

## How far does the growth proof go?

Assume [BOThin](../bsd-order/BOThin.lean#L20) for $G$. Fix a positive magnification $m$.

1. [Interpolation](BQrAt.lean#L58) gives a constant $c$ independent of $n,d$ such that $2m|A_d(n)|\le A_d^{(1)}(n)+cn$, where $A_d^{(1)}$ uses the all-ones row. The two scans use the same quotient and remainder. A finite prefix accounts for the constant.
2. [Disjointness](BQrBudget.lean#L18) bounds the sum of the all-ones contributions by $n^2$. [Sparsity](BQrSparse.lean#L18) makes $c$ times the number of surviving primes at most $n$ once both $r,n$ are sufficiently large. [Summation](BQrBound.lean#L26) gives $m|L_1(n)|\le n^2$. **One cutoff** works as $r$ varies and $n\le r^2$. The earlier [fixed-support theorem](../bsd-finite-support/BFsOrder.lean#L54) allows its cutoff to depend on the support.
3. At $n=r^2$, [bqr_next](BQrNext.lean#L25) allows us to subtract or add $L_1$ in the next square test. The [original square criterion](../bsd-windows/BWnSquare.lean#L20) then identifies fading at depth $i+1$ with the eventual bound $m|R_r(r^2)|\le r^4$ for every fixed positive $m$.

This explains one limitation of inferring rank from the visible multiplicity. Whenever the current layer fades, its unweighted large-prime contribution already passes the size test, regardless of whether a further free enlargement exists. The estimate does not control $L_F$ or $R_r$. The internal [one-step formulation](../bsd-general/BUClaim.lean#L32) still requires fading at depth zero and, for each layer, both directions between a further free enlargement and a further fading pass. Exact recovery of a weight uses an individual prefix. A bound on the scale of its endpoint squared loses that information.

## Review of the joint restrictions

[review_grids.py](review_grids.py) reads the saved kernel. Expanding definition bodies, the two sides share [BUError](../bsd-general/BUGrid.lean#L18) in the RH namespace. A rational pair and a prime cell test the same cubic difference. The shared arithmetic is defined upstream. The cubic, the rule for adjoining points and the eventual size test are choices in the original question. The proof uses each unchanged.

Following definition bodies and theorem types finds 113 declarations in that namespace reaching both **BUIndependent** and **BOThin**. Removing those that reach another such declaration leaves [the same eight definitions and four theorem statements as before](../bsd-finite-support/README.md#which-conjunctions-were-checked). The ten theorem types directly mentioning **BUBSD** all put it on one side of an equivalence. A dependency path helps locate the relevant statements. It cannot decide what their conjunction implies.

Following proof terms instead, [bqr_collect](BQrCollect.lean#L24) reaches **BUFree** and neither **BOThin** nor **BOFades**. The proofs of [bqr_bound](BQrBound.lean#L26) and [bqr_next](BQrNext.lean#L25) reach **BOThin** without using **BUFree** or **BUIndependent**. The combined result preserves the earlier theorems. Its dependency on the definition of **BUBSD** comes through those earlier comparisons.

## Verification

From the project root run

~~~sh
python3 -B bsd-square-grids/check_square_grids.py --build
python3 -B bsd-square-grids/check_square_grids.py --replay
python3 -B bsd-square-grids/check_square_grids.py --inventory
python3 -B bsd-square-grids/test_square_grids.py -v
python3 -B bsd-square-grids/review_grids.py
python3 -B bsd-square-grids/readings.py
~~~

The [checker](check_square_grids.py) reuses the shared guard and compares the input binders with the original selection. It checks the inherited proof data, the direct suppliers of each comparison and the separation of the growth and independence proofs. The [tests](test_square_grids.py) also check that the auxiliary support predicates do not occur directly in the new public comparisons. The [finite calculations](readings.py) exercise 3,624 decompositions over four curves and three depths, plus the example of a dependent mark. They supply no facts to Lean.

The [fresh replay](../verification/bsd-square-grids/replay.txt#L6231) checked 7,111 declarations and 5,700 theorem statements in the general proof without Nat or the field model. The full replay including the closed model checked 10,363 declarations and 8,141 theorem statements. All 42 new theorems and two definitions reported no axioms. The guard discarded two interrupted outputs for the inherited BCrCost module and the retry passed.

All nine evidence tests passed, including the saved inventory comparison. The seven datum tests and 134 thermal tests passed. Directions, RHViews and RHPolarSelection matched the locked reference at `4fe8bb34e` byte for byte.
