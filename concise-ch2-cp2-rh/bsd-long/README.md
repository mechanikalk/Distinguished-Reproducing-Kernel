# What the same signed total says about a marked point

**The general [internal BSD equality](../bsd-general/BUClaim.lean#L26) remains open.** The calculation below separates three questions. Which arithmetic row does the datum give for a specified cubic? What do its signed totals retain about marked cells? Does their growth decide whether a free choice exists?

Read the [comparison of two points](#two-points-on-the-same-curve) first for the distinction between the last two questions. The [proof audit](REVIEW.md) traces where each restriction enters.

## Two points on the same curve

The [contact construction](../bsd-poles/BPoEight.lean#L32) supplies a free position on the cubic with constant $2^3$. Its abscissa satisfies $4(x+2)=1$. In ordinary coordinates the two points to compare are

$$P=(-7/4,\ \pm13/8),\qquad R=(-2,0),\qquad y^2=x^3+8.$$

The Lean statement keeps the ordinate supplied by the construction. The sign shown here describes the two possibilities. [broot_point](selection/BRootPoint.lean#L21) obtains $R$ by taking the opposite of the same input to the cube.

* [broot_stop](selection/BRootZero.lean#L58) applies to **every** point with zero ordinate on every nonsingular member of the family. Its first span consists just of its own abscissa up to row agreement. Any line using that abscissa twice and adding a different row would give a [returning secant](../bsd-cube/BCuRecover.lean#L21) with zero ordinate. The mask condition rules it out.
* [broot_pair](selection/BRootMark.lean#L37) compares deleting $P$ and deleting $R$ from the very same grid. Outside one finite set of primes the remaining counts agree and the remaining index sums differ. The proof uses [both outputs](../bsd-tail/BAIdentify.lean#L20) of the original scan. The same exception works for **every** reading $G$ in the residue test below.
* At depth one both deletions pass that test. Suppose one tried to characterize each proposed point by the conjunction of its local success and the smallness of the unmarked total. The free point would force smallness. Applying the converse to $R$ would make $R$ free too. [broot_each](selection/BRootMark.lean#L70) proves the contradiction, without deciding smallness.

The quantifier is decisive. [BUIndependent](../bsd-general/BUChain.lean#L26) asks **whether some chain exists**. A test of this existence need not identify which point works. The example rules out a stronger pointwise identification. It leaves the existential question intact.

At $p=5$ the original scan uses index $1+x+5y$ in residue coordinates. The [finite calculation](selection/example.py) gives

| Mark | Removed index | Remaining affine hits | Remaining index sum |
|---|---:|---:|---:|
| $R$ | 4 | 4 | 60 |
| $P$ with $y=13/8$ | 8 | 4 | 56 |
| $P$ with $y=-13/8$ | 23 | 4 | 41 |

## The two orders of the scan

Fix the original mask $h$ and coefficient $F$ of a nonsingular equation. Write $G=D^iF$, with $(DG)(m)=\sum_{d\mid m}G(d)$. For side $r>0$ set $n=r^2$ and write

$$
T_G(n)=\sum_{d=1}^n(n+1-d)G(d),\qquad
V_k(n)=\sum_{kd\le n}(n+1-kd)G(d).
$$

The index of a contribution to $T_{DG}(n)$ is $kd$. [blong_transpose](BLongTranspose.lean#L65) reads the same contributions in two orders. For $k>r$ the other index $d$ must be at most $r$. Thus

$$
T_{DG}(r^2)=U_r+Z_r,\qquad
U_r=\sum_{k=1}^r V_k(n),\qquad
Z_r=\sum_{d=1}^r G(d)\underbrace{\sum_{k>r,\ kd\le n}(n+1-kd)}_{W_d}.
$$

No summand is dropped. This split was chosen to use the [proved square test](../bsd-windows/BWnSquare.lean#L29). The equality determines both parts for that split.

Take any positive common multiple $L$ through $r$. The existing reciprocal scan at $r-1$ gives the integer $b=L\sum_{d<r}(r-d)G(d)/d$. [BLongError](BLongError.lean#L22) reads the signed difference

$$E=2LZ_r+nL T_G(r-1)-nr b.$$

[Existence](BLongError.lean#L32), [uniqueness](BLongUnique.lean#L21) and [comparison across clearings](BLongCommon.lean#L20) give $L'E(L)=LE(L')$. The value of $E/L$ cannot be adjusted by choosing a new denominator. Lean uses only sums and products of rows for this comparison.

[blong_weight](BLongWeight.lean#L80) bounds $|2dW_d-n(r-d)^2|$ by $2dn$. Multiplying by the cleared signed entries and [adding the bounds](BLongBalance.lean#L26) gives

$$
|E|\le 2nL\sum_{d=1}^r |G(d)|.
$$

The [absolute first scan](../bsd-magnitude/BMagShift.lean#L101) is $o(r^2)$ at every depth. Hence [blong_small](BLongSmall.lean#L21) proves $E/(Lr^4)\to0$ at every depth. The cutoff precedes the clearing. The estimate is on the difference $E$, so it permits large terms that cancel.

## What survives at a prime

Take $r=p+1$ and $L=pm$ with $p\nmid m$. [blong_cover](BLongCover.lean#L27) supplies such a clearing. Both $2LZ_r$ and $nL T_G(p)$ vanish modulo $p$. In $b$ the only possible survivor is $mG(p)$. Hence [blong_value](BLongDelta.lean#L22) and [blong_delta](BLongDelta.lean#L50) give

$$E_i\equiv-r^3mG_i(p),\qquad E_j-E_i\equiv-r^3m(j-i)\pmod p.$$

This includes primes omitted by the mask. [blong_joint](BLongJoint.lean#L23) gives a common cutoff for two neighboring layers. For every sufficiently large prime and every admissible clearing, both discrepancies are small at the requested magnification and their difference is nonzero modulo $p$.

Now fix $s$ distinct signed rational marks. Outside one finite set of primes the remaining affine count $c$ satisfies $c+G_i(p)=p+i-s$. Consequently

$$p\mid r^3mc-E_i\quad\Longleftrightarrow\quad p\mid i-s.$$

[blong_gap](BLongMark.lean#L33) gives the prime test and [blong_length](BLongRank.lean#L20) identifies success outside a finite omission with $i=s$. [blong_rank](BLongRank.lean#L40) uses an actual [ordered selection](../bsd-removal/BVPick.lean#L19) to recover independence. Freedom over each updated span is essential there.

## The exact growth comparison

[blong_pair](BLongPair.lean#L22) proves, for each actual layer,

$$
\big(T_G(N)=o(N^2)\ \land\ T_{DG}(N)=o(N^2)\big)
\ \Longleftrightarrow\
\bigg(\sum_{d\le N}(N+1-d)\frac{G(d)}d=o(N)\ \land\ U_r=o(r^4)\bigg).
$$

The first condition on the right implies the earlier layer passes. It also implies $Z_r=o(r^4)$ by [blong_tail](BLongTail.lean#L23). [blong_square](BLongSquare.lean#L37) then reduces the next square test to the short spacings. Conversely [bcn_descent](../bsd-center/BCnDescent.lean#L21) supplies the reciprocal condition from the pair of successes. Applying that condition to a single depth would require a separate argument.

For example, with $A=-1,B=1,r=6,L=60$ the original layer gives $U_r=-452$ and $Z_r=461$, so $T_{DF}(36)=9$. Here $T_F(5)=3$, $b=276$ and $E_0=2184$. At the next depth $E_1=1272$. The two residues modulo 5 are 4 and 2. The [finite checks](readings.py) use four curves and compare 372 square decompositions, 120 prime steps including 27 masked cases, and 1,662 possible counts of removed cells. These calculations supply no input to Lean.

## Verification

[blong_return](BLongReturn.lean#L72) and [broot_return](selection/BRootReturn.lean#L78) start at the original binders of [polar_select](../polarization/RHPolarSelection.lean#L46). Each derives its result before recording membership. The [first closed instance](BLongModel.lean#L21) and [second closed instance](selection/BRootModel.lean#L21) are separate from the general proofs.

The commands below run from the project root. The Lean commands use the shared guard. The second kernel driver revalidates every object against its source, compiler, flags, patch and imports. The selection checker also supports a full source rebuild with --replay.

~~~sh
python3 -B bsd-long/check_long.py --replay
python3 -B bsd-long/selection/check_root.py --build
python3 -B bsd-long/replay_checked.py selection
python3 -B bsd-long/check_long.py --inventory
python3 -B bsd-long/selection/check_root.py --inventory
python3 -B bsd-long/test_long.py -v
python3 -B bsd-long/selection/test_root.py -v
python3 -B bsd-long/review_long.py selection
python3 -B bsd-long/readings.py
python3 -B bsd-long/selection/example.py
~~~

The [first replay](../verification/bsd-long/replay.txt) rebuilt 1,726 modules from source and checked 10,645 declarations including 8,395 theorems. The guard discarded 31 interrupted module outputs and repeated their compilations. The [five additional modules](../verification/bsd-long/selection/build.txt) used the same checked sources. The [second driver](../verification/bsd-long/selection/replay.txt) verified all 1,731 module signatures and object hashes, then replayed 10,656 declarations including 8,405 theorems in an empty kernel. Both drivers compared all three input domains with the lock and rejected a deliberately corrupted proof of their respective return theorems.

The [second inventory](../verification/bsd-long/selection/summary.json) records 7,404 declarations and 5,964 theorems in the general proof without the concrete model or Lean natural numbers. All 61 new theorems and eight definitions reported no axioms. The general proof still uses Lean's inherited logic and kernel, including 82 host declarations, 14 project primitives and 13 generated recursors. Replacing those foundations remains open.

As in earlier packages the checker stages the existing [direct cycle patch](../audit/direct-cycle.patch) on temporary copies of two shear proofs. The directions, views and selection sources matched commit `4fe8bb34e` byte for byte. The [datum and thermal audits](../verification/bsd-long/audit.txt) passed all 141 tests. The [13 scan tests](../verification/bsd-long/tests.txt) and [12 selection tests](../verification/bsd-long/selection/tests.txt) passed, including full inventory comparisons, dependency and premise checks, and the finite examples.
