# Reading independence and growth on the same prime grid

**The general [BUBSD](../bsd-general/BUClaim.lean#L26) equality remains open.** The new calculation fixes one signed change on one grid. It recovers the original line test and measures the size of the original total. It also forces a lower bound on the cutoff of any successful fading test.

For a short route through the Lean, start with [BYpEmpty](BYpJoint.lean#L51). It takes no chosen rational point, basis or previous chain. At every depth it gives one row and both comparisons on that row. [BYpJoint](BYpJoint.lean#L23) works with every admissible prefix of marks. The [direct growth theorem](BYpDirect.lean#L41) and [combined theorem](BYpReturn.lean#L24) use the input of [polar_select](../polarization/RHPolarSelection.lean#L46). [byp_model](BYpModel.lean#L21) supplies a closed instance.

## What is fixed by the datum

The selection gives the tables at a marked unit. The question uses the existing short equation, its line closure, the chosen prime omissions and the double total. There is no claim that selection uniquely prescribes which question to ask.

Once the question and equation are fixed, [bb_image](../bsd-block/BBImage.lean#L57) recovers the signed difference $x^3+Ax+B-y^2$ from the labels. A point makes it zero. A cell contributes to the grid count when its square vanishes modulo the prime. [bb_label](../bsd-block/BBSection.lean#L69) gives the prime entry and [bb_unique](../bsd-block/BBUnique.lean#L26) fixes the normalized reading on the whole prime cube. [bu_mask](../bsd-general/BUMask.lean#L25) fixes the mask up to row agreement. [bu_reading](../bsd-general/BUReading.lean#L35) gives existence and agreement at every depth, including agreement of all totals at the same depth.

Write $f$ for that original coefficient and $G_i=D^i f$ for the row after $i$ divisor passes. In the Lean files $F$ names the **marked pairs**, while $G$ names the row being summed. Write

$$T_i(a)=\sum_{d=1}^a(a+1-d)G_i(d).$$

The following identities abbreviate statements on the original relations. No auxiliary number system, lattice or analytic continuation is used.

## A large signed total in every interval

Fix a retained prime $q>2$ before choosing the layer. At $a=q^j$, $b=qa$, $c=qb$, [byp_det](BYpDet.lean#L43) proves

$$f(b)^2-f(a)f(c)=b.$$

At the first step the difference is $q$. Each successive step multiplies the difference by $q$ using the same column recurrence twice. If $b>2k^2$, [one of the three entries](BYpLarge.lean#L22) must exceed $k$ in absolute value.

1. [byp_cover](BYpCover.lean#L22) supplies a power in $[n,q^2n]$. Its next two powers give the [initial bound](BYpBand.lean#L23) in $[n,q^4n]$ for every $k^2\le n$.
2. [byp_lift](BYpLift.lean#L24) uses $DG(q^j)-DG(q^{j-1})=G(q^j)$. Apply the previous bound at $q^2n$ and $qk$. Two entries of size at most $k$ cannot have difference larger than $qk$. The interval factor grows by $q^2$ per pass.
3. [byp_peak](BYpPeak.lean#L21) uses $G_i(d)=T_i(d)-2T_i(d-1)+T_i(d-2)$. Apply the preceding bound at $16n$ and $4k$. At least one of the three totals must exceed $k$ in absolute value.

Thus [BYpGrowth](BYpGrowth.lean#L24) supplies **one** $L$ for every positive starting index $n$ and every $k^2\le n$. There are a power $d$ of that same $q$ and an index $a$ with

$$n\le a\le d\le Ln,\qquad d-a\in\{0,1,2\},\qquad |T_i(a)|>k.$$

The construction uses $L=16q^{4+2i}$ in ordinary notation. The statement requires existence. This is stronger than the [previous unboundedness result](../bsd-cell-loss/BYoFailure.lean#L24) because it bounds the distance to the witness. A square-root lower bound is compatible with $T_i(a)=o(a^2)$.

## What one insertion reveals

For a grid prime $p$ and positive $a$, [BYpRead](BYpRead.lean#L26) fixes $N=p(a+1)-1$, the original output $v$ and threshold $a^2$. [BYpHit](BYpQuery.lean#L22) inserts one pair into the same family and asks whether the signed difference exceeds this threshold in absolute value. There are only two cases.

* The cell was absent from the surviving scan. [byd_skip](../bsd-probe-return/BYdCell.lean#L22) leaves the output unchanged.
* The cell survived. The stride weights are $N+1-pd=p(a+1-d)$, so the change is exactly $pT_i(a)$. [byp_effect](BYpRead.lean#L35) rules out a response when this is too small. [byp_read](BYpRead.lean#L73) produces a response when it is large. [byp_room](BYpRoom.lean#L26) supplies a surviving cell outside one finite prime exclusion, even for the empty family. Its representative need only pass the local grid test.

In particular, the size of the response is the same for every surviving cell. Its location still matters. At sufficient width [byp_hit](BYpWindow.lean#L49) recovers all bounded point tests from the marked pairs and the detected changes, provided $p|T_i(a)|>a^2$. [byp_across](BYpAcross.lean#L35) chooses $a$ in each interval **before** the requested box. Outside a finite prime exclusion depending on that box and index, one endpoint and base output then recover every bounded line calculation for every seed set and every challenger at once.

## The two orders of observation

| What is tested | What must hold |
| --- | --- |
| [Span](BYpSpan.lean#L23) | For a fixed box and every starting index, choose a later $a$. Outside a finite exclusion of primes the observed pairs recover the requested position by the original line rule in that box. |
| [Fading](BYpQuiet.lean#L58) | Outside a finite exclusion, fix $p$. There must be a cutoff $b(p)$ after which **no** insertion gives a response at any $a\ge b(p)$. |

[byp_rank](BYpSpan.lean#L59) recovers the old span, every strict extension test and every chain length. This recovery works at **any** layer. [byp_quiet](BYpQuiet.lean#L31) gives the fixed-prime equivalence with $p|T_i(a)|\le a^2$ eventually. Primes over any requested precision give the full original fading test. Both recoveries use the same signed changes.

The order matters quantitatively. [byp_cutoff](BYpCutoff.lean#L33) excludes finitely many primes **before** taking the scale. Whenever $k^2\le n$ and $(Ln)^2\le pk$, a response occurs in $[n,Ln]$. Indeed the growth witness satisfies $p|T_i(a)|>pk\ge (Ln)^2\ge a^2$. Taking $n=k^2$ with $k>0$ shows that for $p\ge L^2k^3$ every successful cutoff must exceed $k^2$. A common cutoff for all sufficiently large primes would fail at every depth. The actual fading predicate permits $b(p)$ to grow.

## Review of the restrictive conjunctions

The [paper's finite comparison](../../papers/bsd-compact-dual/tex/main.tex#L324) evaluates one realized span. Its [elliptic application](../../papers/bsd-compact-dual/tex/main.tex#L614) invokes common local nodes. Here even the same grid response can recover every chain length at every layer. A proof still has to explain why a chain of length $i$ corresponds to the fixed-prime tail specifically at layer $i$.

* [BBLayer](../bsd-block/BBLayer.lean#L33) has both a bound for the final spacing and a lower bound from a positive chain. The latter works at every layer on indices whose prime factors avoid one finite exclusion. The signed middle sum is the separate cancellation test.
* [bsm_advance](../bsd-smooth/BSmAdvance.lean#L22) identifies advancement with simultaneous readings on two specified marked families. It retains the path for the extended family. It gives an identity of scans, with no bound on their combined size.
* [bsr_match](../bsd-span-growth/BSrMatch.lean#L74) uses the inside reading for independence. The conjunction with fading requires the complementary reading on the same witnesses. [bmv_meet](../bsd-moving-prime/BMvMeet.lean#L33) also characterizes a conjunction. Projecting either result requires its entire hypothesis.
* [BYpEmpty](BYpJoint.lean#L51) exhibits two equivalences on one row. Neither conclusion is an equivalence between the two sides of [BUClaim](../bsd-general/BUClaim.lean#L20). By [bu_step](../bsd-general/BUClaim.lean#L37), what remains is the initial fading estimate and both implications between a further fading pass and an admissible extension.

The [review](../verification/bsd-grid-response/review.txt) separates statement dependencies from proof dependencies. When expanding just the original definitions in the RH namespace, the rank test and the fading test with its coefficient have only `BUError` in common. The new equivalent tests share the signed reads, the marked grid and the double total. Neither `BYpSpan` nor `BYpQuiet` expands to include `BUPoint`, `BUFree`, `BUIndependent`, `BOThin` or `BOFades`. Their identifications with the original tests are proved separately.

In the pinned source search, 47 declarations mention both independence and fading with matching depth names on the original coefficient. Only `BUClaim` literally states the direct equivalence there, as a definition. A source search can miss renamings and consequences of multiple statements. It cannot establish impossibility.

## Finite check

For $y^2=x^3+8$ mark $(-7/4,13/8)$ and insert the root $(-2,0)$. Keep the very same cell at $p=5$. A response means the magnitude of the change is strictly greater than $a^2$.

| Index $a$ | Endpoint $N$ | Threshold | Change at depth 0 | Change at depth 1 |
| ---: | ---: | ---: | ---: | ---: |
| 5 | 29 | 25 | 25 | **75** |
| 23 | 119 | 529 | **−535** | 470 |

At $a=23$ and depth zero the reading moves from $-63$ to $472$, giving $-535=5(-107)$. The two indices reverse which layer responds. This finite comparison settles no tail estimate.

At $p=11$ the mark and $(1,3)$ occupy the same cell. The check keeps that collision, so it never infers recovery of all rational points at these small primes. [readings.py](readings.py) checks the actual selected cells and signs separately from Lean. [Results](../verification/bsd-grid-response/readings.txt) cover 160 interval witnesses and 18,675 insertions.

## Verification

The [kernel replay](../verification/bsd-grid-response/replay.txt) checked 2,949 compiled modules, compared the original three binder domains and rejected a corrupted proof. The independent general kernel checked 9,766 declarations including 7,851 theorems without `Nat` or the field model. With the closed instance it replayed 13,018 declarations and checked 10,292 theorem statements. The [record](../verification/bsd-grid-response/summary.json) lists inherited host logic. Eliminating reliance on Lean itself remains open.

The [checker](check_grid_response.py) verifies the full overlapping proof graph against the [previous package](../bsd-cell-loss/README.md), replacing only its entry points. It also checks that the direct growth proof uses neither rank nor fading. The proof of the grid interpretation of independence uses no fading assumption. The fading interpretation works for every admissible prefix, including the empty one supplied in [byp_empty](BYpJoint.lean#L59). See [tests](../verification/bsd-grid-response/tests.txt) and [upstream checks](../verification/bsd-grid-response/upstream.txt).

Run from the parent directory with the project's compiler, base archive, [staging patch](../audit/direct-cycle.patch) and pinned predecessor inventories. All Lean jobs share the 9,536 MiB guard.

~~~sh
python3 -B audit/datum_lock.py
python3 -B audit/test_datum_lock.py
python3 -B thermodynamics/test_thermal.py
python3 -B bsd-cell-loss/test_cell_loss.py
python3 -B bsd-grid-response/check_grid_response.py --build
python3 -B bsd-grid-response/replay_checked.py
python3 -B bsd-grid-response/check_grid_response.py --inventory
python3 -B bsd-grid-response/review_grid_response.py
python3 -B bsd-grid-response/readings.py
python3 -B bsd-grid-response/test_grid_response.py -v
~~~
