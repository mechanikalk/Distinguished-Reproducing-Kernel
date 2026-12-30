# Which multiplicities affect the signed totals?

The [general internal BSD equality](../bsd-general/BUClaim.lean) remains open. This package isolates a part of the totals which **cannot decide the rank**. It also shows how the prime label survives one step away from that part. On the independence side a single choice can realize many different denominator layers while generating the same extension of the old family.

The notation below describes the recovered rows in ordinary coordinates. All the proofs start from the same [return input](../polarization/RHPolarSelection.lean#L46). There is no additional choice of a lattice, norm, group law or measure.

## One extension across many layers

Let $C$ be the earlier closed family. Write $C[x]$ for its closure after adjoining $x$, and $P_k$ for the earlier [pole family](../bsd-poles/BPoBase.lean). At $k=2^a$ with $a>0$, this tests whether the reduced denominator of the abscissa is divisible by $k$.

Fix a cutoff $t=2^{i+1}$. Given a free adjoining, the previous [reach theorem](../bsd-intersections/BInReach.lean) supplies $z$ in its span at $P_t$, free over $C$. Keep **that same** $z$. For every $2k$ dividing $t$ with $k$ even, and every old $u$ in $P_k$ outside $P_{2k}$, take a chord through $z$ and $u$. The [intersection rule](BSzMeet.lean) gives a point $y$ with

$$
y \in P_k \setminus P_{2k},\qquad y\notin C,\qquad C[y]=C[z].
$$

Indeed $z$ belongs to $P_{2k}$. The [chord](BSzPivot.lean) switches membership there, and the reverse chord recovers $z$ using the same old $u$. The equality concerns the common intermediate extension $C[z]$. It does not assert that $C[z]$ is the whole original adjoining.

For a concrete check on $y^2=x^3-7x+10$, start from $(9/4,19/8)$ and take the third tangent intersection three times. Hold that point fixed. The power of two in its abscissa denominator is $256$. Starting from $(1/4,23/8)$, take both signs at each of the layers $4,16,64$. The six new chord outputs have the same respective layers as these old inputs. The reverse chords all return the fixed point. This calculation tests the chord arithmetic alone.

This works inside every strict descent required by [BUFree](../bsd-general/BUSpan.lean). First drop to a position which cannot recover its predecessor. Then reach $P_t$ inside that smaller span. Recovering the predecessor from the deeper position would already recover it from the smaller span. Thus [bsz_rank](BSzMeet.lean) keeps exactly the original successor rank test when the new position and every strict descent must meet all represented layers simultaneously. The cutoff is fixed before choosing the witnesses. No one rational point has to reach infinitely many thresholds.

## What a last contribution counts

For a row $F$ with $F(1)=1$ put

$$
DF(n)=\sum_{d\mid n}F(d),\qquad TF(n)=\sum_{d\mid n,\ d<n}F(d),\qquad
M_F(N)=\sum_{n=1}^N(N+1-n)F(n).
$$

Here $D$ is the existing full divisor scan, $T$ its [proper part](../bsd-intersections/BInPass.lean), and $M$ the actual signed double total. The depth-$s$ BSD test is $M_{D^s F}(N)=o(N^2)$. The proper scan $T^s F$ gives the $s$-th forward difference in divisor depth.

Start with the all-ones row and form $W_s=T^s\mathbf1$. [Stop](BSzStop.lean) at an index $m$ if $T W_s(m)=0$. This test uses counts, so no cancellation can hide a chain. On every proper divisor one fewer step suffices. Consequently [bsz_last](BSzLast.lean) gives

$$
T^s F(m)=W_s(m),\qquad T^{s+1+j}F(m)=0\quad(j\ge0)
$$

at every stopped index. In ordinary integer notation these are the indices with at most $s$ prime factors counted with repetition. When there are exactly $s$, each surviving path orders those factors and ends at the unit. For example, at order four the weights of $2^4$, $2^2\cdot3\cdot5$ and $2\cdot3\cdot5\cdot7$ are $1,12,24$. The [finite tests](test_examples.py) compare with the multinomial formula. Lean works directly with the scans and uses neither a factor-count function nor a factorial formula.

Let $J_s$ keep $W_s$ at stopped indices and return zero elsewhere. Three estimates are responsible for the global conclusion.

1. [Bound the weights](BSzBound.lean). One has $W_s\le D^s\mathbf1$. For a fixed $i$, adjoining a prime to an index increases $D^i\mathbf1$ by a factor at most $i+1$, including at [repeated primes](BSzDiv.lean). Descent gives $D^i\mathbf1(m)\le(i+1)^s$ on the stopped set.
2. [Bound the number of indices](BSzCover.lean). Choose a finite prime cutoff using the earlier sparse scan. Indices avoiding it have arbitrarily small relative count. A stopped index divisible by a prime of the cutoff comes from the previous stopped set by multiplication by that prime. The [finite cover](BSzCoverParts.lean) adds up those spaced scans. Multiple hits can only increase the upper bound.
3. [Combine the bounds](BSzWeight.lean). At fixed $s$ the first sum of $J_s$ is $o(N)$. Since the entries are counts, the double total is bounded by $N$ times the last first sum. In particular $M_{J_s}(N)=o(N^2)$, with no rank or decay hypothesis.

[BSzRest](BSzRest.lean) subtracts the same $J_s$ from either row. The double totals add back exactly at **every** endpoint. For the proper row subtraction zeros precisely the selected entries and leaves every other value unchanged. For the full row earlier differences still contribute there. In particular

$$
M_{D^s F-J_s}(N)=o(N^2)\quad\Longleftrightarrow\quad
\mathrm{BOFades}(F,s).
$$

This equivalence is unconditional. For $T^s F-J_s$, the comparison with the depth-$s$ BSD test uses fading at all smaller depths, as in [bin_fade](../bsd-intersections/BInFade.lean). [bsz_bridge](BSzLaw.lean) states the full comparison with the original BUBSD on the left of an equivalence. Its proof establishes the equivalence alone.

## The first surviving prime label

Take $F$ to be the original coefficient row of the equation. The omitted prime $2$ has $F(2)=0$. For $p$ odd and $t=2^s$, the index $pt$ escapes the stop at $s$ and stops at $s+1$. Write $R_s=T^s F-J_s$. The [three consecutive double totals](BSzGrid.lean) give the exact jump

$$
M_{R_s}(pt)-2M_{R_s}(pt-1)+M_{R_s}(pt-2)=a_p+s^2.
$$

[One factor of $s$](BSzJump.lean) counts the places to insert $p$. The other is the full preceding sum at $2^s$. At a pure power of a prime $q$, the proper sum equals the full sum at the preceding power, so [the adjacent value](BSzAdjacent.lean) is $T^iF(q^{i+1})=F(q)+i$. Taking $q=2$ and restoring the unit contribution gives the second factor. At depth zero the jump just reads $F(p)$. The [constant offset](BSzOffset.lean) by itself has negligible double total even when placed on the entire next stopped set.

For the same signed cube with $t$ vertices, outside its finite exclusions let $c_p$ count affine cells remaining after removing the corners. Then $N_p=c_p+t$ and $N_p+a_p=p+1$. Thus the observed jump plus $c_p+t$ equals $p+1+s^2$. On $y^2=x^3+8$ the earlier nested cube at $s=4$, $p=61$ gives $c_p=60$, $t=16$ and $a_p=-14$. The remaining totals at $974,975,976$ are $3{,}607{,}241$, $3{,}617{,}382$, and $3{,}627{,}525$. The successive increments are $10{,}141$ and $10{,}143$, so the jump at $976$ is $2$. The check uses a cube from **one** free span. The formula also applies to the cube supplied by an independent chain.

These statements isolate a limitation of counting the last weights. The surviving signed contributions across unbounded indices still have to be controlled in both directions by the strict extension test. A single jump determines a local label. It gives no estimate of that accumulated signed total.

## Verification

Run from the parent directory.

~~~sh
python3 -B bsd-saturation/check_saturation.py --build
python3 -B bsd-saturation/check_saturation.py --replay
python3 -B bsd-saturation/check_saturation.py --inventory
python3 -B bsd-saturation/test_saturation.py -v
python3 -B bsd-saturation/test_examples.py -v
~~~

The [general theorem](BSzReturn.lean) has the original binders of `polar_select`. The [closed instance](BSzModel.lean) uses `polar_closed` and `polar_recover`. The only direct import from outside this package is [BInReturn](../bsd-intersections/BInReturn.lean). The [checker](check_saturation.py) pins the inherited ledger, validates the actual binder domains during replay and checks the dependency separation of the rank and growth calculations. The [evidence tests](test_saturation.py) include changes to the input, conclusions, proofs and inherited records. The [finite examples](test_examples.py) provide no premises to Lean.

The [fresh replay](../verification/bsd-saturation/replay.txt#L4903) compiled 1,174 source modules, including the 20 in this package. The guard discarded four object writes and repeated the affected builds. All 57 new theorems and 12 definitions reported no axioms. The kernel matched the three input domains to `polar_select` and rejected a corrupted proof of `bsz_return`. The directions, views and selection files match commit `4fe8bb34e` byte for byte.

The [saved inventory](../verification/bsd-saturation/summary.json) records 6,366 declarations and 5,087 theorems in the general proof without Lean natural numbers or the field model. With the closed instance the empty kernel checked 9,618 declarations including 7,528 theorems. The general proof retains 82 host declarations, 14 project primitives and 13 generated recursors. Lean still provides types, propositions, binding, predicate quantification, reduction and kernel checking. Elimination of those dependencies remains open.

All 13 package tests passed, comprising seven finite checks and six evidence checks. The 462 earlier BSD tests, seven datum lock tests and 134 thermodynamics tests also passed.
