# One sign on the same prime intersections

**The general internal [BUBSD](../bsd-general/BUClaim.lean#L26) remains open.** The new restriction is that a sufficiently late failure of the square bound forces **one endpoint and one sign** to work for the original total and every eligible deletion. The witness is chosen before the prime products vary. The result uses no assumption about independent directions or previous fading.

Start with [byn_direct](BYnDirect.lean#L37) for the proof from [polar_select](../polarization/RHPolarSelection.lean#L46). Its conclusion [BYnCore](BYnDirect.lean#L24) applies to every nonsingular masked equation and every actual depth. [BYnJoint](BYnJoint.lean#L25) applies it on a single family of marks. [byn_return](BYnReturn.lean#L24) retains the earlier results on the same selected tables. [byn_model](BYnModel.lean#L21) gives the closed instance.

## What the datum fixes

Let $F=\mathrm{BUCoeff}(A,B,h)$, $G=D^i F$ and $T_G(n)=\sum_{1\le v\le n}(n+1-v)G(v)$, using the existing divisor pass and two nested totals. For a product $u$, write $R_u(n)$ for the same reading with all multiples of $u$ removed from **the input** $F$ before the $i$ passes. For example $u=p^2q$ removes the common multiples at this multiplicity. An index divisible by $p$ alone stays.

The [gap proof](../bsd-prime-multiplicity/BRcGap.lean#L32) supplies $d,t>0$ and $s=d+1$ before the depth is supplied. Every prime $p\nmid t$ satisfies $p\nmid h$ and $s(|F(p)|+2)\le dp$. An enlargement of the exclusion must preserve this same bound. The mask $h$ and $F$ stay fixed.

[BYnForce](BYnForce.lean#L22) together with [BYnFound](BYnStart.lean#L23) and [BYnPeak](BYnPeak.lean#L27) says the following.

1. Fix $m>0$, set $\ell=2s^2m$ and prescribe any lower endpoint $b$.
2. There exist counts $a,c$ such that for every positive $N\ge c$, either $m|T_G(N)|\le N^2$ or there are a positive $n\in[b,N]$ and a single $z\in\{\ell,-\ell\}$ with
   $$
   z(T_G(n)-E)>n^2,\qquad z(R_u(n)-E)>n^2.
   $$
3. Both inequalities hold for every allowed $E$. The second holds for every $u\le n$ formed by $j>0$ primes outside $t$, with repetitions counted, whenever $u^3\le n$ **or** $j\ge a$.

Zero is always allowed. The stronger statement uses the [existing allowance](../bsd-common-primes/README.md) from $G$ itself. With $r=1+\lfloor\sqrt n\rfloor+4\pi(n)$, it allows every whole $E$ with
$$
 |E|\le i\sum_{r<p\le n}\left|\sum_{pv\le n}(n+1-pv)G(v)\right|.
$$
The outer sum ranges over primes and the inner indices are positive. This includes the actual total correction from [bym_restore](../bsd-common-primes/BYmPass.lean#L28). At depth zero only zero is allowed. The cube cutoff and the previous outer cutoff are proof choices. No uniqueness of these choices is claimed.

## How the restriction is obtained

* [byn_local](BYnLocal.lean#L40) uses the earlier prefix. A nonempty product has stride at least two. The [intersection estimate](../bsd-prime-multiplicity/BRcShrink.lean#L38) saves a factor $d/s$ on the removed contribution. [byn_window](BYnLocal.lean#L22) makes one threshold work for all $u^3\le n$. For a required count $b'$ it suffices that $n\ge (b')^3$, since then $(b')u^2\le n$.
* [byn_start](BYnStart.lean#L33) scans the actual prefix. Either it is bounded at one fixed radius or it contains the common witness. The radius is fixed before choosing the prefix length. [byn_peak](BYnPeak.lean#L37) uses the exact sum of removed and retained terms, followed by the same signed comparison for all allowed changes.
* [byn_long](BYnLong.lean#L23) uses the earlier multiplicity bound with that fixed radius. [byn_error](BYnLong.lean#L53) controls the allowance from the same prefix. [byn_lower](BYnLower.lean#L30) reduces a radius $r'+1$ to $r'$ for $r'\ge s$, using $d(r'+1)+1\le sr'$. The scan always retains the alternative of an actual witness in the prescribed interval.
* [byn_force](BYnForce.lean#L30) iterates this reduction to $s$ at precision $sm$. It needs no infinite maximum and assumes no common sign.

## What the restrictive conjunctions supply

[brc_corners](../bsd-prime-multiplicity/BRcCorners.lean#L55) already gives one family of cells and one actual row from a chain. [byn_joint](BYnJoint.lean#L42) keeps that family, the chain, the exclusion and the divisor row fixed across products and endpoints. Every prime dividing any allowed product uses the same family. The cube trace equals the original coefficient. The proof in reverse recovers the chain from one of the actual runs. Counting corners by itself would discard the insertion constraints.

[BYnMarked](BYnMarked.lean#L22) asks for each positive precision $\ell$, at every sufficiently large endpoint and for each orientation $z=\pm\ell$, for one prime $p$ outside the fixed exclusion, $p^3\le n$, with $zY_p(n)\le n^2$. Here $Y_p(n)$ is the [unmodified marked reading](../bsd-moving-prime/BMvCells.lean#L22). The two signs may use different primes. There is no adjustable correction in this test. [byn_read](BYnRead.lean#L23) proves $Y_p(n)=R_p(n)$ on that run. [byn_marked](BYnMarked.lean#L31) proves that the test is equivalent to fading. The forward proof can keep a fixed prime. The reverse uses zero correction in [the more general test](BYnSide.lean#L23), which contradicts a common sign whenever a late failure occurs.

### Is the coefficient still free?

[BCuReading](../bsd-cube/BCuTrace.lean#L49) already settles the identification for a fixed trace, exclusion, unit value and edge rules. Every admissible row agrees with the coefficient for the enlarged mask on positive inputs. Its fading test at **each** depth agrees with the original one. This transports any proven bound. It does not select a depth at which the bound holds.

The [statement review](../verification/bsd-common-sign/review.txt) finds four innermost occurrences of both BCuTrace and BOFades after expanding definitions. In addition to BCuReading and the new BYnJoint, they are the following two comparisons.

* [bjt_pair](../bsd-prime-recovery/BJtPair.lean#L34) starts with independence at the successor depth and supplies equal traces on the old and new cubes. The final comparison preserves fading under restriction for each depth separately.
* [bul_face](../bsd-uniform-loss/BUlCommon.lean#L49) uses a pair of cubes. Its [first clause](../bsd-uniform-loss/BUlCommon.lean#L21) requires fading to get the prime witness. The second applies on an axis and supplies negative entries at a common prime square. Those are individual entries.

A separate source review of the six files under [bsd-remainders/marks](../bsd-remainders/marks/BMkReturn.lean#L21), outside the replay inventory, found a family with both free and dependent marks. It proves independence at depth one and agreement with the prime count test there. It makes no assertion of fading. Those files supply no input to this package.

One existing example shows exactly which information disappears. [BMvPair](../bsd-moving-prime/BMvPair.lean#L23) on $y^2=x^3+8$ supplies a free point and a point that fails the same freeness test. Outside any prescribed finite prime exclusion it finds a retained prime where their surviving counts agree, their position sums differ, and the two signed readings agree for **every** positive endpoint. [bmv_exchange](../bsd-moving-prime/BMvExchange.lean#L21) explains why equal counts suffice. The curve still has the free point. This example rules out identifying the freeness of a particular mark from that reading alone. It leaves the existential rank question intact. [BYdJoint](../bsd-probe-return/BYdJoint.lean#L25) uses comparisons with further insertions to retain span information.

There are two distinct conclusions in the conjunction. The chain supplies the shared readings and the equivalence between the marked test and fading. Getting the inequality itself still requires a proof. In particular [bmv_meet](../bsd-moving-prime/BMvMeet.lean#L33) identifies a simultaneous test with independence **and** fading. Projecting fading out of that test first requires the simultaneous test. Likewise the [earlier depth-zero clauses](../bsd-prime-tail/README.md#L77) keep their premises.

The [successor equivalence](../bsd-general/BUClaim.lean#L37) isolates the remaining work. At zero [bu_begin](../bsd-general/BUChain.lean#L34) supplies the empty chain. One still needs the square bound for $F$. At each successor one needs the next divisor total to fade exactly when a chain of the previous depth admits a strict extension. In the new test the forward task is to force the one-sided inequality from the fixed family. The reverse task is to produce a chain from fading without already assuming a marked family. Both are internal implications.

## Finite check

[readings.py](readings.py) independently computes 18,054 eligible complementary readings across 1,974 depth and endpoint pairs for $y^2=x^3+8$. For a finite illustration take $d=2,s=3,t=42,a=3,m=100$ and depth one. The [sample](../verification/bsd-common-sign/readings.txt) compares the actual sums and both extremes of the allowed changes.

| Endpoint | Full total | After removing multiples of $475=5^2\cdot19$ | Allowance | Common sign at scale 1,800 |
| ---: | ---: | ---: | ---: | :--- |
| 700 | 14,908 | 5,868 | 2,206 | positive |
| 780 | 14,465 | 2,225 | 3,438 | none |
| 800 | 12,157 | −883 | 3,872 | none |

At 800 the full total breaks the square bound at precision 100, yet this deletion reverses the sign. The interval formulation allows a witness earlier than the failed endpoint. These finite parameters illustrate the predicates. They do not certify the eventual thresholds in the proof.

## Reproduction

From the parent directory run the following commands. The build and the replay share the project's single Lean guard with a 9,536 MiB limit.

~~~sh
python3 -B audit/datum_lock.py
python3 -B audit/test_datum_lock.py
python3 -B thermodynamics/test_thermal.py
python3 -B bsd-common-primes/test_common_primes.py
python3 -B bsd-common-sign/check_common_sign.py --build
python3 -B bsd-common-sign/replay_checked.py
python3 -B bsd-common-sign/check_common_sign.py --inventory
python3 -B bsd-common-sign/review_common_sign.py
python3 -B bsd-common-sign/test_common_sign.py -v
python3 -B bsd-common-sign/readings.py
~~~

The [build](../verification/bsd-common-sign/build.txt) reports no axioms for 12 definitions and 23 theorems in 16 new modules. A shutdown warning after writing BYnModel caused the guard to discard and repeat that compilation successfully. The [replay](../verification/bsd-common-sign/replay.txt) verified 2,918 compiled modules and compared all three binder domains against the locked input for both public proofs. The independent general check covers 9,708 declarations and 7,812 theorems without Nat or the concrete field model. The full empty-kernel replay covered 12,960 declarations and rejected a deliberately corrupted proof of byn_return.

The [earlier checks](../verification/bsd-common-sign/audit.txt) cover the datum lock and 161 tests. The [13 package tests](../verification/bsd-common-sign/tests.txt) include negative controls for added premises, missing dependencies, altered statement components and changed predecessor declarations. The [ledger](../verification/bsd-common-sign/summary.json) records 2,964 source files, 82 inherited host declarations and 14 project primitives. The [separate inventory check](../verification/bsd-common-sign/inventory.txt) matched the saved evidence, including the inherited proofs and source fingerprints.

The direct proof reaches 3,942 declarations. It has no dependency on BUFree, BUChain, BUIndependent, BUAdvance, BOThin, BOFades, BUClaim or BUBSD. The combined proof retains earlier comparisons with the conjecture. The presence of its name in that larger graph does not certify the conjecture. The [review](../verification/bsd-common-sign/review.txt) separates direct uses in proofs from occurrences in statements and definitions. The search for matching binders can miss renamings and compositions.

This package imports local predecessors only. The general proof inherits Lean's types, propositions, predicate quantification, reduction and kernel checking. The closed example uses the earlier concrete tower through polar_closed. Reproduction requires the project's compiler, base archive, [staging patch](../audit/direct-cycle.patch) and pinned predecessor inventories. The numeric example supplies no proof data.
