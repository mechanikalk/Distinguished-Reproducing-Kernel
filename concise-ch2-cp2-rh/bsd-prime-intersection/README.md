# What an independent direction changes in the prime count

**[The general internal BSD equality](../bsd-general/BUClaim.lean#L26) remains open.** For a pair of actual selections at consecutive depths, [bic_pair](BIcPair.lean#L22) proves an exact compensation at every prime outside one finite exclusion. The number of corners doubles and the remaining count drops by exactly the old number of corners. Both readings recover the same signed coefficient. The [estimate on intersections](BIcBand.lean#L24) then applies at every depth, including zero, independently of the existence of a selection.

[The public theorem](BIcReturn.lean#L99) starts at the original binders of [polar_select](../polarization/RHPolarSelection.lean#L46). It proves [BIcResult](BIcReturn.lean#L23) on the selected solution, then records it. [bic_model](BIcModel.lean#L21) supplies the closed instance. This extension imports [the previous result](../bsd-span-tests/BSxReturn.lean#L23) and its own local files. No external lattice, point group, part of the BSD equality or asymptotic estimate has been added to the datum.

## Which quantities can change together?

Both readings use the same [cubic difference](../bsd-general/BUGrid.lean#L18). The signed equation, the closure operation and the test on the double running sum are the choices already made in [the question](../bsd-general/README.md). For given coefficients $A,B$, [bu_mask](../bsd-general/BUMask.lean#L25) fixes the mask up to row agreement. [bu_reading](../bsd-general/BUReading.lean#L35) fixes the count and the total for each depth up to the same agreement.

A [selection](../bsd-removal/BVPick.lean#L19) records a chain of strict enlargements with their signed points. [bv_pick](../bsd-removal/BVPick.lean#L25) obtains these witnesses from a chain. The [freedom test](../bsd-general/BUSpan.lean#L41) applies to **every** new position over the earlier closed family. Multiple observations of one direction do not supply this test over an enlarged family.

For two such selections of lengths $i$ and $i+1$, let $c_p,c'_p$ count the affine cells left after deleting the respective nonempty corners. The empty corner accounts for the additional unit in the [projective count](../bsd-general/BUCount.lean#L17) $N_p$. [bic_balance](BIcBalance.lean#L22) uses uniqueness of this count and the doubling of the corner count to give

$$
c_p+2^i=N_p=c'_p+2^{i+1},\qquad c'_p+2^i=c_p,\qquad
a_p=p+1-N_p.
$$

The same prime and the same $a_p$ work throughout. [bic_corners](BIcCorners.lean#L50) recovers the original selection from [the joint conditions](BIcCorners.lean#L35) by retaining the [successive tests](../bsd-paired-powers/BPySteps.lean#L43) over the earlier spans. Counting alone would discard those tests. [bic_pair](BIcPair.lean#L22) allows even two different sets of generators. It supplies products of every length whose prime factors all see both selections.

On $y^2=x^3+8$ at $p=7$, there are 11 affine cells. Removing $(2,4)$ leaves 10. The counts $11+1$ and $10+2$ both yield $a_7=8-12=-4$. This is a finite calculation of the count, with no inference of independence. The reading after $i$ divisor passes at a retained prime is $a_p+i$. The change in that reading and the change in the number of corners have different sizes.

## Signed total on an intersection

Write $F$ for the original [BUCoeff](../bsd-general/BULocal.lean#L26), $D$ for the existing divisor sum and $G=D^i F$. To see the contribution of the indices divisible by a product $u$, use

$$
H_u=D^i(\mathbf 1_{u\mid\cdot}\,F),\quad
T_H(n)=\sum_{m=1}^n (n+1-m)H(m),\quad
A_p(H;n)=\sum_{pm\le n,\ m\ge1}(n+1-pm)H(m).
$$

The predicate on the index is applied **before** the divisor sums. Applying it afterwards would lose contributions from divisors. [bic_intersect](BIcSplit.lean#L40) keeps all mixed multiples and higher powers exactly once. For a fresh retained prime $p$ with $p\nmid u$, [bic_layer](BIcLayer.lean#L54) and [bsx_change](../bsd-span-tests/BSxSquare.lean#L43) give, for every positive endpoint,

$$
T_{H_{pu}}(n)+p A_{p^2}(H_u;n)=a_p A_p(H_u;n).
$$

The prime square term remains present beyond the first occurrence of $p^2$. The formula applies to every depth and every presentation of the two rows. A selection only gives another reading of the multiplier in this equation.

### A uniform estimate

[The existing prime bound](../bsd-moving-prime/BMvBase.lean#L50) supplies $d>0$, $s=d+1$ and an exclusion $t>0$ before any depth or product is chosen. For every prime $p\nmid t$, the mask retains $p$ and $s(|a_p|+1)\le dp$. The number $t$ can be enlarged for the joint observations above. This does not change $F$.

Take any [product](BIcPrime.lean#L18) $u$ of $j$ distinct primes outside that exclusion. [bic_delta](BIcDelta.lean#L22) needs the previous bound only through indices $b$ with $pb\le n$. Iterating in [bic_scale](BIcScale.lean#L35) gives

$$
\left(\forall b\le m,\ k|T_G(b)|\le r b^2\right)
\ \Longrightarrow\
\left(\forall n\le um,\ s^j k|T_{H_u}(n)|\le d^j r n^2\right).
$$

There is an **unconditional** consequence. [bcv_first](../bsd-collisions/BCvFirst.lean#L69) controls the first running sum. [bic_start](BIcStart.lean#L21) converts this into the premise above with $r=m$, for all sufficiently large $m$ at each fixed precision $k$. Hence [bic_band](BIcBand.lean#L24) gives

$$
m d^j\le s^j,\quad n\le um
\quad\Longrightarrow\quad k|T_{H_u}(n)|\le n^2.
$$

The cutoff on $m$ precedes the choice of $j,u,n$. [bic_power](BIcPrime.lean#L75) proves that $j=dm$ suffices, and [bic_supply](BIcPrime.lean#L31) supplies products of each requested length. This estimate bounds one intersection at a time. Summing many such estimates would require control of overlaps and signs.

## Which conjunctions already occur?

| Earlier result | Restriction to keep in view |
| --- | --- |
| [bu_detect](../bsd-general/BUDetect.lean#L21) | A single rational pair must pass the prime tests. The count at a prime sums over pairs. |
| [bmd_rank](../bsd-depth-mass/BMdRank.lean#L40) and [bws_rank](../bsd-depth-signs/BWsRank.lean#L47) | Both take fading at the requested depth as a hypothesis. They still require a run to conclude independence. |
| [bmv_meet](../bsd-moving-prime/BMvMeet.lean#L33) | Its left side includes the bound on the corrected reading in addition to the selection. Its right side is the conjunction of independence and fading. |
| [bsx_joint](../bsd-span-tests/BSxJoint.lean#L23) | The bound on the signed observation remains part of the witness required at the next depth. |
| [bic_pair](BIcPair.lean#L22) | The two selections yield common primes and an exact change of count. The estimate on intersections holds for those primes even without the selections. |

A proof of $(P\land Q)\leftrightarrow R$ would supply both tests if we already had $R$. In the two earlier joint tests, a proof that supplies only the selections leaves the size clause of $R$ unproved.

## What remains to prove

[bic_parts](BIcParts.lean#L21) splits the original total into this intersection and the complementary sum $T_{D^i(\mathbf 1_{u\nmid\cdot} F)}(n)$. The latter contains every index missing **at least one** factor of $u$. The [fixed finite support theorem](../bsd-finite-support/BFsOrder.lean#L54) restricts all prime factors to a finite set. Its cutoff depends on the set. [bfs_uniform](../bsd-finite-support/BFsPrefix.lean#L36) identifies the extra uniformity needed when that set grows.

[bic_recover](BIcRecover.lean#L22) proves that the original growth test holds exactly when the following [remainder test](BIcParts.lean#L66) holds. For every positive precision $k$ and requested minimum length $l$, there is one cutoff such that at every later positive $n$ there is a product $u\le n$ of at least $l$ distinct eligible primes with

$$
k\left|T_{D^i(\mathbf 1_{u\nmid\cdot} F)}(n)\right|\le n^2.
$$

The product may depend on $n$. In the reverse implication, [bic_hold](BIcHold.lean#L31) uses just $k=2$ and $l=2d$ to obtain a global square bound by descent. It then takes [one length threshold](BIcParts.lean#L38) for all products and uses the two estimates at precision $2k$. In the forward implication, [bic_tail](BIcTail.lean#L39) obtains smallness for **every** sufficiently long eligible product, with a common endpoint cutoff for the remainders.

The missing inference is still [bu_step](../bsd-general/BUClaim.lean#L37). It requires the full growth estimate at depth zero and an equivalence between an actual further enlargement and the estimate after another divisor pass. The compensation identity leaves the remainder uncontrolled. It gives neither a counterexample to the rank equality nor a proof that the datum cannot imply it.

## Verification and examples

The [guarded build](../verification/bsd-prime-intersection/build.txt) compiled all 18 new Lean modules. The 35 theorems and four definitions reported no axioms. The [fresh replay](../verification/bsd-prime-intersection/replay.txt) verified the compiled objects for 2,001 modules, compared all three input domains against the original theorem and rejected a corrupted proof. The general proof reaches 7,918 declarations and 6,408 theorems without Lean natural numbers or the field model. Including the closed model, the kernel checked 11,170 declarations and 8,849 theorem statements. The [inventory](../verification/bsd-prime-intersection/summary.json) records 82 inherited host declarations, 14 project primitives and 13 generated recursors for the general proof. Lean still supplies binding, predicate quantification, reduction and the kernel.

The [review](../verification/bsd-prime-intersection/review.txt#L226) finds ten theorem types mentioning BUBSD directly. All ten are equivalences. The [dependency check](../verification/bsd-prime-intersection/review.txt#L347) shows that the intersection bound uses neither the independence test nor the fading test. The [joint count proof](../verification/bsd-prime-intersection/review.txt#L369) uses the actual freedom and selection tests, with no fading hypothesis. The public result retains the older equivalences through the previous result. This explains why the target name appears in its dependency graph.

The [finite calculations](../verification/bsd-prime-intersection/readings.txt) use the [existing coefficient reader](../bsd-general/readings.py) independently of Lean. On $y^2=x^3-x+1$, taking $u=5\cdot7\cdot11$ and $n=1000$ gives the following values.

| Depth | Intersection | Remainder | Total |
| ---: | ---: | ---: | ---: |
| 0 | 9,856 | −3,200 | 6,656 |
| 1 | 13,552 | −15,159 | −1,607 |
| 2 | 17,248 | 766,273 | 783,521 |
| 3 | 20,944 | 5,210,354 | 5,231,298 |

The small sample primes check the exact split, both strides and the finite product of the actual single-prime bounds. They need not avoid the particular exclusion used to obtain the general estimate. The table makes no asymptotic claim.

From the project root, the first two commands use the shared guard. The remaining checks read saved evidence or perform finite calculations.

~~~sh
python3 -B bsd-prime-intersection/check_intersection.py --build
python3 -B bsd-prime-intersection/replay_checked.py
python3 -B bsd-prime-intersection/check_intersection.py --inventory
python3 -B bsd-prime-intersection/test_intersection.py -v
python3 -B bsd-prime-intersection/review_intersection.py
python3 -B bsd-prime-intersection/readings.py
~~~

[Datum and thermodynamics checks](../verification/bsd-prime-intersection/audit.txt) include byte comparisons of the three input sources with commit `4fe8bb34e`. [The regression suite](test_intersection.py) checks the quantifier order, the two rows at one depth, the square correction, altered premises, missing dependencies and changes to inherited declarations. All [15 regression tests](../verification/bsd-prime-intersection/tests.txt) passed.
