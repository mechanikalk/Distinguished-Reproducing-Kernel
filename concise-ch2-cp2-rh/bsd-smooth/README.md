# What freedom remains in the signed totals?

**The general [internal BSD equality](../bsd-general/BUClaim.lean#L26) is open.** The new [return theorem](BSmReturn.lean#L179) uses the original input of [polar_select](../polarization/RHPolarSelection.lean#L46). Its [conclusion](BSmReturn.lean#L27) holds for each nonsingular short integral equation at each depth. [bsm_model](BSmModel.lean#L21) gives a closed instance.

The proposed marks can be tested with many different rows of cofactors. Matching the **actual change** in the signed totals at every prefix forces the cofactor row, entry by entry. [bsm_identify](BSmIdentify.lean#L24) proves this without assuming even a starting value for the trial row.

## Start with the same cubic

Fix $A,B$ and their [own mask](../bsd-general/BUMask.lean#L18) $h$. Both readings use the [difference](../bsd-general/BUGrid.lean#L18) $x^3+Ax+B-y^2$. [bu_detect](../bsd-general/BUDetect.lean#L21) gives a direct identification when **one fixed rational pair** passes every required prime test. Counting the passing cells of each grid forgets which pairs furnished them.

Once the question specifies the cubic, the line rule and the growth test, [BIvJoint](../bsd-inversion/BIvJoint.lean#L24) and [its proof](../bsd-inversion/BIvJoint.lean#L47) fix the normalized coefficient, the depth from one matching prime, and the totals up to row agreement. Its two conclusions about independence and fading preserve each test separately. The uniqueness of the selected tables alone has not been shown to select the question itself.

Write $F$ for [BUCoeff](../bsd-general/BULocal.lean#L26), $D$ for the [divisor pass](../bsd-order/BOScan.lean#L52), $G=D^iF$ and $H=DG$. The existing double total and the contribution from spacing $d$ read

$$
T_H(n)=\sum_{k=1}^n(n+1-k)H(k),\qquad
A_d(G;n)=\sum_{m\ge1,\ dm\le n}(n+1-dm)G(m).
$$

The displayed notation abbreviates the existing scans. The proof takes no table of integers as input.

## Which spacings carry the change?

For any positive $q\le n$, [bsm_each](BSmGroup.lean#L47) supplies both readings and proves

$$
\sum_{\substack{d\le n\\q\mid d}} A_d(G;n)=A_q(H;n).
$$

This includes composite $q$. [bsm_multiple](BSmSingle.lean#L27) reads divisibility by passing the indicator of a single position through $D$. [bsm_commute](BSmCommute.lean#L30) and [bsm_shift](BSmShift.lean#L36) read the same rectangle in both orders.

Take a positive $r$ and a prefix $n\le r^2$ of its returned square. Each spacing $d\le n$ has at most one prime divisor $p>r$, occurring once. Otherwise $d>r^2$. Define $V$ to be the sum of $A_d(G;n)$ over spacings whose prime divisors are all $\le r$, including $d=1$. Write $X$ for the complementary sum. [bsm_split](BSmSplit.lean#L35), [bsm_outer](BSmOuter.lean#L23) and [bsm_packet](BSmPacket.lean#L21) give

$$
T_H(n)=V+X,\qquad X=\sum_{r<p\le n} A_p(H;n),\qquad
|X|\le U=\sum_{r<p\le n}|A_p(H;n)|.
$$

Here and below $p$ runs over primes. Each magnitude is taken **after** grouping all multiples of $p$. At $r=10,n=100$ the group for 11 includes $11,22,\ldots,99$, so the mixed spacing 77 contributes exactly once. On $y^2=x^3-x+1$ at depth zero the prime spacings contribute 734 and the mixed spacings 1,151. The full identity is $-80=-1965+1885$.

## Recover the cofactor from the change

At each prime use the existing [complementary weights](../bsd-affine/BLWeight.lean#L20) $C_G(p)=p-G(p)$ and $C_H(p)=p-H(p)$. [bsm_price](BSmPrice.lean#L21) gives $C_G(p)=C_H(p)+1$. For a single trial row $I$ write

$$
L_G(I;r,n)=\sum_{r<p\le n} C_G(p) A_p(I;n)
$$

and likewise for $L_H$. [bsm_change](BSmChange.lean#L45) gives $L_G(H;r,n)=L_H(H;r,n)+X$. In the example above $57322=55437+1885$. This numerical identity includes masked primes. The interpretation by actual remaining cells below applies at sufficiently late primes.

**Converse.** Suppose $L_G(I;r,n)=L_H(I;r,n)+X$ at all prefixes of every sufficiently late returned square. Keep both weights and the spacings defining $X$ fixed. Then $I(m)=H(m)$ for every positive $m$ up to row agreement.

1. [bsm_difference](BSmChange.lean#L22) expresses the difference using a single copy of each prime contribution of $I$. [bsm_read](BSmRead.lean#L21) compares the resulting double totals for $I$ and $H$.
2. Given $m>0$, [bsm_sample](BSmSample.lean#L22) supplies an arbitrarily late $r$ with $p=r+1$ prime and $m+1\le r$. Hence $pm=rm+m\le rm+r\le r^2$.
3. [bsm_twice](BSmUnscan.lean#L41) undoes both sums inside that same square. At $pm$ the only prime above $r$ is $p$. Its weight is one. [bsm_at](BSmSample.lean#L43) recovers the cofactor at $m$. Conversely, agreement on every positive input preserves the scans.

For $p=11$, $m=7$ the three values $X(10,75),X(10,76),X(10,77)$ are $1018,1051,1081$. The second difference $1081-2\cdot1051+1018=-3$ recovers $H(7)$. The proof uses the same $r$ for all three values. Comparing only square endpoints would discard these observations.

## Which marked selections survive?

[bsm_places](BSmPlaces.lean#L22) tests a fixed span and fixed marked pairs by replacing the weights with actual remaining cell counts. It requires the mask miss and the [path](../bsd-grids/BGdPath.lean#L21) on each returned prime square. Every step must satisfy [BUFree](../bsd-general/BUSpan.lean#L41) over its predecessors. At $n=p=r+1$ the cofactor is read only at 1. This explains why the selection test alone works for **any** unit cofactor and why the independent comparison with $X$ matters.

[bsm_pair](BSmPair.lean#L22) fixes the earlier span, the earlier marks and the proposed pair before any window varies. It recovers both specified final families from the two scans at one common cutoff. [bsm_advance](BSmAdvance.lean#L22) proves that existence of this joint reading with a curve point is equivalent to existence of a free extension. In the reverse direction an ordering of the enlarged family supplies a last step. The theorem leaves open whether the proposed point can always be taken last over the given earlier family.

Dropping the path would lose a restriction. On $y^2=x^3+Ax$ for nonzero $A$, [bv_example](../bsd-removal/BVOrigin.lean#L49) proves that the single mark $(0,0)$ fits the count at depth one yet admits no independent selection with those marks.

## What growth is forced?

For the actual curve rows, [bsm_result](BSmReturn.lean#L136) proves

$$
\mathrm{BOFades}(F,i+1)
\quad\Longleftrightarrow\quad
V(r,r^2)=o(r^4)\ \text{and}\ U(r,r^2)=o(r^4).
$$

There is no fading assumption at depth $i$. [bsm_growth](BSmGrowth.lean#L24) proves more in the forward direction. For each positive count $m$ one cutoff $b$ gives $m|V|\le n^2$ and $mU\le n^2$ for every $r,n\ge b$ with $n\le r^2$. [bsm_absolute](BSmAbsolute.lean#L22) uses interpolation for $H$, disjoint multiples and the bound on the number of large primes. [BSmSize](BSmSize.lean#L21) takes the magnitude using the two signs already in the box test. On $y^2=x^3-7x+10$ at depth zero with $r=16,n=220$, the group for 17 is $-34$, $X=6622$ and $U=6690$. Different groups can cancel. Fading constrains even the sum of their magnitudes.

Conversely [bsm_square](BSmGrowth.lean#L70) applies both bounds at twice the requested magnification and uses $|X|\le U$. The [existing square criterion](../bsd-windows/BWnSquare.lean#L21) applies to the actual next layer.

## What the conjunction leaves open

The same signed change now identifies the cofactor and appears in both tests. Neither exact recovery nor a count of marks supplies the two eventual bounds. Conversely those bounds have not supplied a path of free choices. [bu_step](../bsd-general/BUClaim.lean#L37) still requires both directions at every depth and the depth-zero bound for $T_F$. The [unconditional estimate](../bsd-collisions/BCvFirst.lean#L69) controls the first running sum. The [residue class criterion](../bsd-collisions/BCvGaps.lean#L128) would suffice for the double total if the required eventual bound on a whole class were supplied.

[review_smooth.py](review_smooth.py) traces the replayed definition bodies and theorem types. Among the 115 RH statements or definitions reaching both **BUIndependent** and **BOThin**, the innermost ones are the [same eight definitions and four theorem types previously reviewed](../bsd-finite-support/README.md#which-conjunctions-were-checked). The ten theorem types directly mentioning **BUBSD** place it on one side of an equivalence. Tracing proof terms separately shows that **bsm_identify** uses neither **BUFree** nor **BOThin**. The proof of **bsm_pair** reaches **BUFree** without using **BOThin**. The proof of **bsm_growth** reaches **BOThin** without using **BUFree**. This search locates where to examine a possible implication. It cannot prove that no such implication exists.

## Verification

From the project root run

~~~sh
python3 -B bsd-smooth/check_smooth.py --build
python3 -B bsd-smooth/check_smooth.py --replay
python3 -B bsd-smooth/check_smooth.py --inventory
python3 -B bsd-smooth/test_smooth.py -v
python3 -B bsd-smooth/review_smooth.py
python3 -B bsd-smooth/readings.py
~~~

The [checker](check_smooth.py) uses the shared process guard and a fresh empty-kernel replay. It compares the entry binders to the locked input and checks inherited declarations against [the preceding inventory](../verification/bsd-square-grids/summary.json). The [tests](test_smooth.py) check the joint signatures, the direct dependencies, and the separation of the growth and selection proofs. [Finite calculations](readings.py) check 1,812 splits and 317,928 individual groups on four equations at three depths. An additional 1,656 checks recover individual cofactor entries and detect single-entry changes. These calculations provide no input to Lean.

The [fresh kernel replay](../verification/bsd-smooth/replay.txt#L6348) checked 7,152 declarations and 5,739 theorem statements in the general proof without Nat or the field model. Including the closed model it checked 10,404 declarations and 8,180 theorem statements. All 41 new theorems and both definitions reported no axioms. The guard discarded interrupted outputs and successfully retried BCvSlopeSingle, BWnShift, BQrReturn, BSmPair and BSmRead.
