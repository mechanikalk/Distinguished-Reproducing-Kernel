# What the original prime coefficients force about cancellation

**The [general internal rank equality](../bsd-general/BUClaim.lean#L26) remains open.** The [direct theorem](BYqDirect.lean#L61) proves a lower bound at **every sufficiently large endpoint**, including after any fixed finite prime exclusion. It also determines exactly when both signs carry at least quadratic weight in the original double sum. The earlier [peak bound](../bsd-depth-mass/BMdPeaks.lean) and [loss bound](../bsd-negative/BNgGrowth.lean) held at arbitrarily late endpoints and applied at every depth. The stronger tail estimates here concern depth zero.

Read [BYqCore](BYqDirect.lean#L27) for the unconditional conclusions. [BYqJoint](BYqJoint.lean#L23) has a separate implication **assuming** the original fading test at zero. [byq_return](BYqReturn.lean#L24) retains the preceding results and [byq_model](BYqModel.lean#L21) supplies a closed instance. Both the direct theorem and the combined theorem take the original input of [polar_select](../polarization/RHPolarSelection.lean#L46).

## What is fixed

The two return rules select the tables at a marked unit. The BSD question specifies a short equation and two tests. The selected tables give the [same cubic discrepancy](../bsd-block/BBImage.lean#L57) for the rational incidence and the grid test. For a fixed equation the [mask](../bsd-general/BUMask.lean#L25) is unique up to row agreement. The [prime steps](../bsd-block/BBUnique.lean#L26) fix the normalized coefficient row $F$. The [divisor passes and totals](../bsd-general/BUReading.lean#L20) agree on equal depths. The [loss calculation](../bsd-cancellation/BClForced.lean#L60) agrees across all admissible representatives.

For a row $R$ write

$$
P_R(n)=\sum_{i=1}^n |R(i)|,\qquad
T_R(n)=\sum_{i=1}^n(n+1-i)R(i),\qquad
A_R(n)=T_{|R|}(n),\qquad
C_R(n)=A_R(n)-|T_R(n)|.
$$

Here $A_R$ counts both signs with positive weights. The loss $C_R$ equals twice the smaller of the two sign totals. The following statements use only the existing scans and comparisons.

* [byq_all](BYqAll.lean#L35) gives positive fixed $k,g$ with $n\le kP_R(n)$ and $n^2\le gA_R(n)$ eventually. This holds for $R=F$ and for each restriction of $F$ to indices coprime to a given positive $t$. The cutoff and multipliers may depend on the equation and exclusion.
* [byq_loss](BYqLoss.lean#L48) and [byq_core](BYqDirect.lean#L36) prove that a negative entry of $F$ exists if and only if some fixed $k>0$ satisfies $n^2\le kC_F(n)$ eventually. For $A=0$ or $B=0$ the existing grid calculation gives a zero prime entry at a retained prime. The recurrence forces $F(p^2)=-p$, opposite to $F(1)=1$.
* [byq_joint](BYqJoint.lean#L30) proves that **if** $F$ fades at zero, then for each of the rows $R$ above one $k>0$ works for all requested multipliers $m>0$. Beyond a cutoff depending on $m$, both $n^2\le kC_R(n)$ and $m|T_R(n)|\le C_R(n)$ hold at every endpoint. The proof first applies the fading test at $k=2g$ and then at $km$. The latter controls the residue by the very same loss.

## Why distinct contributions can be added

Fix a retained prime $q>2$ outside the exclusion. For a source $m$ coprime to $q$, the mask and the exclusion, use the test [BYqImage](BYqImage.lean#L22) on indices $n$

$$
\forall u,\qquad m\mid u\ \longleftrightarrow\ \exists j,\ n\mid u^2q^j.
$$

Testing two proposed sources at one another proves [uniqueness](BYqImage.lean#L39). A full prime power $p^e$ in $m$ allows us to use both exponents $2e-1$ and $2e$ in $n$ away from $q$. The [stride proof](BYqStride.lean#L22) multiplies each magnitude by the actual magnitude at the selected power. The two resulting sets of indices are [disjoint](BYqStride.lean#L52) because the shorter factor would otherwise have a cofactor divisible by $p$.

[BYqPart](BYqPart.lean#L22) allows a scan to leave terms out. It can only take zero or the original magnitude at that very index. The proofs construct the contributing subscans and bound their sum by the full scan. The subscan may depend on the source and cutoff. The multiplier is fixed before either is given. Neither BYqCore nor BYqJoint asks for a subscan, auxiliary prime or assignment of indices.

## Why the constant survives each prime

[byq_blocks](BYqBlocks.lean#L24) constructs a fixed $\ell>0$ such that, for each allowed source $m$ and each $z>0$, the contribution $U$ assigned to $m$ through $m^2z$ satisfies $\ell U^2\ge m^2z$. At the unit the [three consecutive powers](../bsd-grid-response/BYpBand.lean) of $q$ supply a singleton, or the unit itself suffices for a small cutoff.

Write $m=d b$ with $d=p^e$, $a=d^2$, $c=a/p$, and $W=b^2z$. Apply the same bound for $b$ at **two different cutoffs**, $pW$ and $W$. Their contributions $U,V$ satisfy

$$
\ell U^2\ge pW,\qquad \ell V^2\ge W.
$$

Multiplication by $c$ and $a$ takes both scans to $aW$. Put $x=|F(c)|$, $y=|F(a)|$ and $v=|F(p)|$. From the [signed determinant](../bsd-grid-response/BYpDet.lean) and the next column step, [byq_cost](BYqCost.lean#L31) proves $a\le p x^2+y^2+vxy$.

* If $v^2\le4p$, squaring gives $2\ell UV\ge vW$. Expanding the square now gives $\ell(xU+yV)^2\ge aW$. The mixed term pays for the entire $vxy$ contribution.
* If $4p\le v^2$, the [same recurrence](BYqHyper.lean#L74) gives $x^2\ge c$. Then $\ell x^2 U^2\ge cpW=aW$ already.

Thus [the combined step](BYqJoin.lean#L29) retains $\ell$ independently of how many prime factors have been used.

Choose $s$ divisible by the mask, $t$ and $q$, with $s^2\ge4\ell$. At $N=(sr)^2$ use $m=sj+1$ for $0\le j<r$. For each such $m$ take $z$ with $m^2z\le N\le4m^2z$. Each [contribution](BYqExtend.lean#L23) is at least $r$. [byq_pack](BYqPack.lean#L21) sums the $r$ disjoint contributions to get $r^2$. [byq_tail](BYqTail.lean#L41) fills the intervals between square cutoffs and doubles the scan.

For the signed conclusion, [bng_rough](../bsd-negative/BNgRough.lean) uses a negative $F(d)$ and the indices coprime to $d$ to bound the loss at $dn$. [byq_slope](BYqLoss.lean#L24) applies the bound at multiples that give an integral slope. The existing monotonicity of this slope transfers the estimate to every later cutoff within a factor of four. Conversely, evaluating the tail at its first allowed endpoint gives positive loss. A finite prefix with positive loss contains a negative entry.

## The remaining rank question

The [paper's finite rank comparison](../../papers/bsd-compact-dual/tex/main.tex#L324) compares two evaluations of a realized span. The [elliptic application](../../papers/bsd-compact-dual/tex/main.tex#L614) invokes agreement on the local nodes. In the Lean question, the identification of the grid data is already available. The following quantifiers explain what it still leaves to prove.

1. [BYpJoint](../bsd-grid-response/BYpJoint.lean#L23) recovers the test for each proposed chain length $s$ at **any** observation depth $i$. It does not assert existence at each length or select $s=i$. The same result equates fading at $i$ with a tail condition for every prime outside one finite exclusion. Its cutoff may depend on the prime.
2. [bmv_meet](../bsd-moving-prime/BMvMeet.lean#L33) has independence **and** fading on one side. The other side requires a marked chain and a bound on its signed reading at the same endpoint. Extracting the chain alone discards that bound.
3. [bu_step](../bsd-general/BUClaim.lean#L37) reduces the exact target to zero-depth fading and the equivalence of one further fading pass with an extension satisfying the [intermediate closed-family test](../bsd-general/BUInterval.lean#L23). At zero, the empty chain is already available. Even a large lower bound on both signs leaves the size of their difference to be proved.

### Where extra freedom really enters

There is a specific loss of information on the independence side. [BVPick](../bsd-removal/BVPick.lean#L19) tests each new position against its evolving span using BUFree. [bv_forget](../bsd-removal/BVPick.lean#L32) also gives a [BVList](../bsd-removal/BVList.lean#L28), which only checks that the position differs from earlier ones. [bk_supply](../bsd-growth/BKMarks.lean#L25) constructs such lists of **any prescribed length within a single adjoining**. The [column identity](../bsd-spacing/BSpMarked.lean#L21) holds for these lists too. The count shift by the list length therefore certifies how many marks were made. Its proof never uses that many independent directions.

The existing Lean has a concrete test on $y^2=x^3+8$. [BYjStart](../bsd-grid-split/BYjStart.lean#L23) supplies a free position at $x=-7/4$ and a point $(-2,0)$ which fails freeness. At $p=11$, removing $(-7/4,13/8)$ or $(-2,0)$ leaves 10 cells in either case. The remaining position sums are 634 and 659. The finite check illustrates the different positions. [BYjTwo](../bsd-grid-split/BYjPair.lean#L25) proves the two marked growth tests equivalent and rules out identifying **individual** freeness with those tests for both marks. It does not decide whether some independent chain reaches a specified depth.

The restrictive conjunction that does recover freeness is [bk_room](../bsd-growth/BKRoom.lean#L34). For a closed family $C$ and a live position $x$, it requires $x\notin C$. For **each** new position $y$ in the enlarged span it then requires **one** intermediate closed family containing the old family, lying in the span of $y$, missing $y$, and admitting arbitrarily long lists outside the old family. The proof constructs the family before the list length is requested. For the converse, [lines 46–53](../bsd-growth/BKRoom.lean#L46) use **only length one**. If the family $H$ contains one mark $z$ outside $C$, then $z$ is in the span of $y$. Recovering $y$ from $C,z$ would put $y$ in $H$, contrary to its exclusion. This proves the strict drop required by BUFree. Repeating the argument for every new $y$ suffices. Freeness then supplies a family that works for all lengths. See also the [pointwise and closed-family equivalence](../bsd-general/BUInterval.lean#L30).

### The four advancement proofs

Expanding the statements of the pinned Lean declarations reveals four theorems at the first point where both BUAdvance and BOThin occur, together with the definition of BUStep. These are the specific restrictions that matter.

| Existing result | What it supplies | What still has to hold |
| --- | --- | --- |
| [bcn_sample](../bsd-center/BCnSample.lean#L43) | Independence or an advance gives an equivalence between fading and a test on a slice. | The [mesh estimate](../bsd-bounds/BGrMesh.lean#L24) on that slice must still be proved. |
| [bcn_marks](../bsd-center/BCnMark.lean#L34) | An advance and a list give simultaneous prime marks, cells and active slices. | [Activity](../bsd-slices/BSlActive.lean#L21) transports fading between the slice and the original row. Its last implication starts by assuming next-depth fading. |
| [bop_slice](../bsd-opposite/BOpSlice.lean#L32) | An advance gives arbitrarily distant slices with a pointwise bound. | The [conclusion about the previous depth](../bsd-opposite/BOpSlice.lean#L22) requires next-depth fading and a further bound on the slice. |
| [bsp_span](../bsd-spacing/BSpSame.lean#L91) | One free extension gives marked lists of any requested size. | The [simultaneous column clause](../bsd-spacing/BSpSame.lean#L62) takes fading as an input. A list of marks records a different condition from a chain of free extensions. |

The [review](../verification/bsd-square-mass/review.txt) lists the binder dependencies separately from the result constants and includes the surrounding statements. A name search can miss a derivation by composition. It cannot establish impossibility.

## Finite example

For $y^2=x^3+8$, $q=5$, source $m=7$, the indices through 1,000 are $7,35,49,175,245,875$ with entries $-4,0,9,20,0,0$. At 1,000 the full row gives $T=-7336$, $A=1378328$, $C=1370992$. The [finite checks](readings.py) compare both constructions of the index sets and recompute the weighted signs. Their [output](../verification/bsd-square-mass/readings.txt) uses finite unit bounds for illustration only. Lean takes no numerical proof data from this script.

## Verification

The [guarded build](../verification/bsd-square-mass/build.txt) used the existing single-process guard. During the [initial checks](../verification/bsd-square-mass/draft.txt) the guard stopped two runs after their objects were written. The build discarded those objects and recompiled them successfully. The [fresh replay](../verification/bsd-square-mass/replay.txt) checked all 2,969 compiled modules and the three input binder domains against polar_select. The independent kernel without Nat or the field model checked 9,814 declarations and 7,890 theorems. With the model it replayed 13,066 declarations and checked 10,331 theorem statements. A deliberately corrupted proof was rejected. The direct result alone uses 3,982 declarations including 3,309 theorems.

The [checker](check_square_mass.py) compares the overlapping dependencies with the pinned preceding inventory. It rejects any dependency of the direct proof on BUIndependent, BUFree, BUAdvance, BOFades, BOThin or BUBSD. The separate byq_pay proof takes BOThin as an explicit input. The [record](../verification/bsd-square-mass/summary.json) tracks inherited host logic. Full independence from Lean remains open. The [inventory](../verification/bsd-square-mass/inventory.txt), [tests](../verification/bsd-square-mass/tests.txt) and [upstream checks](../verification/bsd-square-mass/upstream.txt) are recorded separately.

Run the following from the parent directory with the project's compiler, base archive, staging patch, guard and predecessor inventories.

~~~sh
python3 -B audit/datum_lock.py
python3 -B audit/test_datum_lock.py
python3 -B thermodynamics/test_thermal.py
python3 -B bsd-grid-response/test_grid_response.py
python3 -B bsd-square-mass/check_square_mass.py --build
python3 -B bsd-square-mass/replay_checked.py
python3 -B bsd-square-mass/check_square_mass.py --inventory
python3 -B bsd-square-mass/review_square_mass.py > verification/bsd-square-mass/review.txt
python3 -B bsd-square-mass/readings.py
python3 -B bsd-square-mass/test_square_mass.py -v
~~~
