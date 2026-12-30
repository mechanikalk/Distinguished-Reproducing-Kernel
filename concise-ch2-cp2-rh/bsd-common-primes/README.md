# Where the depth still affects the signed totals

**All large primes can use the original coefficient at every depth.** The remaining inputs to the current row are confined to indices whose prime factors lie below the same cutoff. The original rank equality [BUBSD](../bsd-general/BUClaim.lean#L26) remains open.

Read [BYmJoint](BYmJoint.lean#L25) and [its proof](BYmJoint.lean#L36) first. They apply to each nonsingular short integral equation, its own nonzero mask, and **each actual divisor pass**. [bym_direct](BYmDirect.lean#L47) proves the estimate with the input of [polar_select](../polarization/RHPolarSelection.lean#L46). [bym_return](BYmReturn.lean#L30) retains the [preceding results](../bsd-prime-tail/README.md) on those same tables. Each records membership after proving its conclusion. [bym_model](BYmModel.lean#L21) supplies the closed instance.

## Which inputs occur on both sides?

Fix $F=\mathrm{BUCoeff}(A,B,h)$ and $G=D^i F$, where $D$ is the [original divisor pass](../bsd-order/BORepeat.lean#L20). Write
$$
T(n)=\sum_{d\le n}(n+1-d)G(d),\qquad
U_p(n)=\sum_{pd\le n}(n+1-pd)G(d)
$$
with positive indices. We retain exactly the [previous cutoff](../bsd-prime-tail/BYlCut.lean#L23)
$$
r=1+\lfloor\sqrt n\rfloor+4\pi(n).
$$
It is a choice for organizing the proof. The recovered square and prime count fix its value once the formula has been chosen. No selection of this formula by the datum is claimed.

For each $n$, let $S$ be the part of $T(n)$ at indices with every prime factor at most $r$. Write $\sum_p$ below for primes $r<p\le n$. Then
$$
V_i(n)=S+\sum_p F(p)U_p(n),\qquad
T(n)=V_i(n)+i\sum_p U_p(n).
$$

* [bym_base](BYmBase.lean#L32) proves the equality. A positive index through $n\le r^2$ has at most one prime above $r$, with exponent one. The full column therefore carries $G(p)$ and the restored column carries $F(p)$. The [prime step](../bsd-order/BOPrime.lean#L55) gives $G(p)=F(p)+i$.
* [bym_read](BYmRead.lean#L57) proves the cofactor input can be literally restricted to indices with all prime factors at most $r$. The proof [transports the two scans](BYmRead.lean#L26) at the same endpoint, including terms of weight zero. Whenever $pd\le n$ with $p>r$, one has $d\le r$.
* [bym_restore](BYmPass.lean#L28) supplies a reading and proves the equality for **every** such reading. [bym_pass](BYmPass.lean#L44) proves the square test for $T$ is equivalent to the square test for $V_i$. Its reverse assumes no growth estimate on $T$ and no lower fade.

For independence, [bo_index](../bsd-order/BOIndex.lean#L26) reads $G(2)=i$ because two divides the mask. [bym_marks](BYmMarks.lean#L36) proves an equivalence with [one fixed family of marks](BYmMarks.lean#L24). For every sufficiently late endpoint and each outer prime, the original coefficient and the fixed reading at two must satisfy
$$
 F(p)+G(2)+Y_p=p,
$$
where $Y_p$ is the count of affine cells remaining on the actual grid path. The cutoff already includes two at these endpoints. The pairs and the span are fixed before the endpoints and primes vary. The path retains [freeness at each insertion](../bsd-grids/BGdPath.lean#L21).

This narrows the comparison. The signed bound can ignore **every explicit increment at the outer prime**, even when all directions act together. The same increments still affect the cofactor and inside rows. The occurrence of $i$ in the prime count alone does not derive the bound. Conversely the existence of a small sum has yet to produce the free steps on a single family. No change of coordinates or external identification is required for either outstanding implication.

## Why the entire increment can be removed

Put $M(n)=\sum_p |U_p(n)|$. Each column is summed with its signs before taking its magnitude. For every positive count $a$, [bym_gain](BYmGain.lean#L32) supplies **one threshold before the row, $m$ or $k$ is supplied**. For every later positive endpoint,
$$
\big(\forall\,0<d<n,\ m|T(d)|\le k d^2\big)
\quad\Longrightarrow\quad a m M(n)\le k n^2 .
$$

For example, when $|T(n)|/n^2$ dominates all earlier ratios, take $m=n^2$ and $k=|T(n)|$. This gives $aM(n)\le |T(n)|$. The earlier bounds in this application refer to the same row as the columns. No assertion that such record endpoints are frequent is needed.

The proof uses two ranges at the **same** endpoint.

1. Put $c=2a$ and $s=cr$. The earlier [range theorem](../bsd-prime-tail/BYlRange.lean#L26) eventually gives $r\le s\le n$. Apply [prime sparsity](../bsd-grid-split/BYjSparse.lean#L20) at $s$ with $c^2$. Then $c\pi(s)\le r$. Also $c\pi(n)\le s$ since $\pi(n)\le r$. [bym_range](BYmRange.lean#L22) proves the two comparisons together. The intermediate $s$ only splits the existing sum.
2. [bym_prefix](BYmPrefix.lean#L23) applies interpolation to the shorter scan of primes through $s$, retaining $n$ inside every column. [bym_pay](BYmPay.lean#L22) bounds the sum of magnitudes on $r<p\le s$ by $kn^2/(cm)$ for positive $m$. The same calculation bounds $s<p\le n$ using $s$ in place of $r$. [bym_split](BYmSplit.lean#L28) proves exact addition, including the boundary.
3. [bym_control](BYmControl.lean#L43) absorbs any fixed number $i$ of copies of the columns, uniformly for every signed change $t$ with $|t|\le iM(n)$. The actual correction $i\sum_p U_p(n)$ [lies in this interval](BYmControl.lean#L32).

## One successful choice controls every choice

[BYmFit](BYmStart.lean#L22) permits a new choice of $t$ for each endpoint and reading. Suppose that eventually some such $t$ satisfies $2m|T(n)-t|\le n^2$. Then [bym_limit](BYmLimit.lean#L22) proves that eventually
$$
 m|T(n)|\le n^2,\qquad
 \forall |t'|\le iM(n),\quad m|T(n)-t'|\le n^2.
$$
[The induction](BYmStart.lean#L27) first obtains a fixed positive $k$ with $m|T(d)|\le k d^2$ at every $d$. A bounded prefix supplies the initial $k$. The gain at factor two closes the induction using $k+1\le 2k$. The gain at $4k$ then bounds both the chosen and the competing correction at precision $4m$. The two errors together cost at most half the final allowance. [bym_every](BYmEvery.lean#L36) gives the corresponding equivalence at all precisions.

At depth zero the allowance is zero. The comparison then gives back the original test. In particular it does not prove the initial bound in [BUStep](../bsd-general/BUClaim.lean#L32). As $n$ increases, the inside set also increases. Omitting an arbitrary **fixed** finite set of primes cannot justify omitting that growing set.

## Checks

[readings.py](readings.py) checks $y^2=x^3+8$ over five depths and 254 endpoints. At $n=20000$, $r=9190$ and 1,123 outer primes occur. At this endpoint the script also recomputes each pass retaining only divisor spacings with all prime factors at most $r$. Agreement with $V_i$ under that separate implementation is a finite check. The formal theorem uses the explicit [restricted reading](BYmRead.lean#L22).

| Depth | $T(n)$ | $V_i(n)$ | $T(n)-V_i(n)$ |
| ---: | ---: | ---: | ---: |
| 0 | −986,936 | −986,936 | 0 |
| 1 | −1,028,240 | −7,266,930 | 6,238,690 |
| 2 | 386,163,164 | 373,535,908 | 12,627,256 |
| 3 | 3,637,742,548 | 3,618,576,850 | 19,165,698 |
| 4 | 19,228,063,352 | 19,202,209,336 | 25,854,016 |

The difference need not scale linearly across rows because $U_p$ itself uses $G$. At this particular endpoint the only possible cofactors are one and two. Their readings are $1$ and $i$. The sum of $20001-p$ over the outer primes is $6163752$, and the sum of $20001-2p$ over the ones with $2p\le20000$ is $74938$. This gives a useful check of the mixed indices,
$
T(20000)-V_i(20000)=6163752\,i + 74938\,i^2.
$
The second factor of $i$ in the last term is the reading at two. This calculation uses the depth of a pass regardless of whether an independent chain at that depth exists.

The [readings](../verification/bsd-common-primes/readings.txt) also check ten nonempty pairs of prime ranges at $n=1000000$ using only cofactors through three. These calculations do not estimate an infinite tail.

The [build log](../verification/bsd-common-primes/build.txt) collects the incremental checks of all 17 new Lean modules. All 12 definitions and 23 theorems report no axioms. The [earlier checks](../verification/bsd-common-primes/audit.txt) include the datum lock and predecessor tests. The general proof inherits the existing Lean logic and recursors.

Run from the parent directory, with the shared guard for Lean. The replay checks the [staging patch](../audit/direct-cycle.patch), compiler, flags, imports, source and object hashes.

~~~sh
python3 -B bsd-common-primes/check_common_primes.py --build
python3 -B bsd-common-primes/replay_checked.py
python3 -B bsd-common-primes/check_common_primes.py --inventory
python3 -B bsd-common-primes/review_common_primes.py
python3 -B bsd-common-primes/test_common_primes.py -v
python3 -B bsd-common-primes/readings.py
~~~

The [kernel replay](../verification/bsd-common-primes/replay.txt) verified 2,902 compiled modules, compared all three binder domains with the original input, replayed 12,928 declarations in an empty kernel and rejected a deliberately corrupted proof. The combined general theorem uses 9,676 declarations including 7,792 theorems, without Nat or the concrete field model. The [ledger](../verification/bsd-common-primes/summary.json) includes 2,948 source files.

The [review](../verification/bsd-common-primes/review.txt) separates dependencies in proofs from the statements they prove. The proof of bym_limit uses neither BUIndependent nor BOThin, and bym_marks uses no BOFades. The latter still reaches BUFree through BGdPath. The six earlier [depth-zero clauses](../bsd-prime-tail/README.md#L77) retain their restrictions. The inventory search cannot rule out every composition of earlier results.

All [20 tests](../verification/bsd-common-primes/tests.txt) passed, including mutations of the original input, shared cutoff, cofactor row, fixed marks, signs, order of quantifiers and strict endpoint. The separate [inventory check](../verification/bsd-common-primes/inventory.txt) compares the saved kernel output and all inherited declarations with the pinned sources.
