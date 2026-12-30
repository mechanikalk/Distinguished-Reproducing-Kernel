# What a single marked cell forces

**[BUBSD](../bsd-general/BUClaim.lean#L26) remains open.** A fixed mark gives two different measurements of exactly the same signed change. The result below separates what this forces at one prime, at arbitrarily large primes and with one proposed cutoff for every prime. The last requirement fails even for a genuine independent extension.

Start at [byo_direct](BYoDirect.lean#L43), which uses the exact input of [polar_select](../polarization/RHPolarSelection.lean#L46). [BYoCore](BYoDirect.lean#L26) gives the growth implication across all depths. [BYoJoint](BYoJoint.lean#L27) gives the simultaneous prime and span comparisons. [byo_return](BYoReturn.lean#L24) retains the [previous results](../bsd-common-sign/README.md) on the same selected tables. [byo_model](BYoModel.lean#L21) gives a closed instance.

## What is fixed, and where a choice could enter

The datum selects the two tables. The [paper](../../papers/bsd-compact-dual/tex/main.tex#L324) reads two ranks from one realized span. In the Lean question, the short equation, line closure and two nested sums specify which observations to compare. There is no theorem here that the datum uniquely selects this question.

Expanding both rank definitions in the checked RH namespace gives one shared definition, [BUError](../bsd-general/BUGrid.lean#L18). The [point test](../bsd-general/BULine.lean#L19) sets this difference to zero on one rational pair. The [grid test](../bsd-general/BUGrid.lean#L24) tests its square for divisibility at each cell. Both use the same underlying arithmetic. Counting the hits loses their individual positions. This is a statement about the definitions. Theorems can still link the resulting observations.

Given a nonsingular short equation, [bu_mask](../bsd-general/BUMask.lean#L25) fixes its mask $h$ up to row agreement. [biv_project](../bsd-inversion/BIvMatch.lean#L22) fixes the normalized coefficient $F$ from the projected labels and edge rules. [bu_reading](../bsd-general/BUReading.lean#L20) fixes each repeated divisor row $G_i=D^i F$ and its totals up to row agreement. [biv_prime](../bsd-inversion/BIvMatch.lean#L43) even detects the depth from one prime entry when the inputs agree. Thus the existential row in the fading condition supplies no adjustable coefficients.

For a chosen row $G$, write $P(n)=\sum_{j=1}^n G(j)$ and $T(n)=\sum_{j=1}^n P(j)$. All inequalities below abbreviate internal relations on the original counts, products and signed sums.

## The same observation in both bounds

Fix the prefix of marked points and a fresh insertion. On each surviving prime grid the [actual scans](BYoScan.lean#L23) lose one count, a position sum $t$ and a sum of prefix counts $d$. By [byj_cell](../bsd-grid-split/BYjCell.lean#L47),

$$1\le t,d\le p^2,\qquad t+d=p^2+1.$$

For each positive $n$, [byo_response](BYoResponse.lean#L49) chooses $N$ and $\delta$ **before** any prefix or insertion. For every completed scan, the signed readings before and after insertion exist and satisfy

$$N=p(n+1)-1,\qquad U_{\rm before}(N)-U_{\rm after}(N)=\delta=pT(n).$$

Indeed the difference is the [stride total](../bsd-probe-return/BYdLoss.lean#L56), whose weight $N+1-pj$ at that endpoint equals $p(n+1-j)$. The [joint test](BYoScan.lean#L43) asks for $|t\delta|\le N^2$ and $|d\delta|\le N^2$ together at all sufficiently large endpoints, with the same mark, prime, layer and readings. Applying it at the displayed endpoint gives

$$(p^2+1)|pT(n)|\le 2N^2\le 8p^2n^2.$$

* **One prime.** [byo_bound](BYoBound.lean#L34) and [byo_cap](BYoCap.lean#L23) give $p|T(n)|\le 8n^2$ eventually. The factor eight comes from $N\le 2pn$. It is a proof estimate.
* **Arbitrarily large primes.** [byo_reverse](BYoCap.lean#L43) fixes the prefix and insertion. For precision $m$, choose a successful $p\ge 8m$, then use its cutoff. This gives $m|T(n)|\le n^2$ eventually. Conversely [byo_forward](BYoScan.lean#L50) uses fading of the stride total at the two fixed positive weights. [byo_fixed](BYoRun.lean#L51) gives the equivalence on the actual successor row outside one finite exclusion.
* **One cutoff across primes.** [byo_peak](BYoFailure.lean#L24) supplies arbitrarily late $n$ with $|T(n)|>1$ at every depth. For that same $n$, [byo_failure](BYoFailure.lean#L56) takes primes above $8n^2$. Success of both bounds would imply $|T(n)|\le 1$. For each retained prime a single $N,\delta$ therefore defeats the conjunction for every completed insertion. The [joint theorem](BYoJoint.lean#L27) supplies actual scans at those primes for the fixed prefix and point, including the complete next run if the extension is free. This rules out a cutoff independent of the prime, even if measured in $n$. Fading allows the cutoff in this test to depend on $p$.

## One quadratic bound controls changes at every depth

Suppose $|T(n)|\le k n^2$ eventually at any one depth. A single successful prime above gives such a bound. The proof does not assume a chain. For any fixed $c>0$ put $r=\lfloor\sqrt n\rfloor$, $L=cr$ and $s=n+L$. The [existing chord estimate](../bsd-windows/BWnChord.lean#L30) gives

$$T(s)=T(n)+LP(n)+E,\qquad 2c^2|E|\le L^2s$$

for all sufficiently large $n$. Once $r\ge c$ we have $s\le 2n$, so $|E|\le n^2$. [byo_chord](BYoChord.lean#L23) gives $|LP(n)|\le(2k+1)s^2$. Taking $c$ sufficiently large for each requested precision before choosing $n$, [byo_slope](BYoSlope.lean#L23) gives $P(n)=o(nr)$. [byo_core](BYoDirect.lean#L33) transports this through [bwn_same](../bsd-windows/BWnTransfer.lean#L66) to **every** depth of the same equation. At each such depth [bwn_flat](../bsd-windows/BWnFlat.lean#L30) gives $T(n+j)-T(n)=o(n^2)$ uniformly for $0\le j\le Cr$ for each fixed positive $C$. These estimates control changes. The original test concerns the size of $T(n)$ itself.

## Review of the rank claim

[BYoRun](BYoRun.lean#L24) retains the whole preceding run, the insertion and both losses. At the next step [byo_run](BYoRun.lean#L31) uses the strict span test [bsg_meet](../bsd-signal/BSgMeet.lean#L33) for that point over that particular preceding span. Freshness alone means the coordinate was absent from the marked list. [byj_pair](../bsd-grid-split/BYjPair.lean#L67) exhibits a fresh point already in the old span when a nonempty prefix has a free extension. The equivalence in [byo_fixed](BYoRun.lean#L51) works for either fresh point. Consequently it cannot by itself identify which point extends the chain.

[bmv_meet](../bsd-moving-prime/BMvMeet.lean#L33) characterizes the **conjunction** of independence and fading. Its forward proof projects both from the joint test. Its reverse proof takes both as inputs. [bu_step](../bsd-general/BUClaim.lean#L37) isolates what is still needed. Depth zero requires fading of the original coefficient. At every successor, fading of the next divisor row must imply and follow from existence of an admissible extension. Establishing the two observations on the same equation does not discharge either implication.

Two earlier conjunctions are particularly close to the new growth result. [BXqTogether](../bsd-column-test/BXqRank.lean#L54) uses an eventual quadratic bound on the original row to obtain a supply of primes. Its rank equivalence has independence **and** that supply on one side. [BXyJoint](../bsd-column-weight/BXyJoint.lean#L69) gives marked readings from a free point. The separate implication relating signed runs to independence takes a bound on the original row. Neither supplies that bound by projecting the independent family. The [review](../verification/bsd-cell-loss/review.txt) checks expanded statement dependencies separately from proof dependencies and prints the clauses with their binders. The source search found 46 declarations using matching depth names for independence and fading of this coefficient. Only [BUClaim](../bsd-general/BUClaim.lean#L20) states their direct equivalence in that form, as a definition. A search by name alone can miss renamings or a composition of several results.

The [original prime cube](../RHPrimeCube.lean#L48) fixes the common endpoint of six orders while retaining readings for individual paths. [BCuReading](../bsd-cube/BCuTrace.lean#L49) identifies the prime trace and preserves the original fading test at every given depth. Neither identification singles out the successful depths. The number-theory comparison of tests at one input and the complexity comparison of costs on one request motivated keeping the witnesses fixed. The proofs here import no complexity assumptions.

## A finite check

On $y^2=x^3+8$ take depth one, $p=7$, $n=13$ and $N=97$. Both insertions change the reading from 1,724 to 1,297. Here $T(13)=61$, $\delta=427$ and $N^2=9{,}409$.

| Inserted point | $t$ | $d$ | $\lvert t\delta\rvert$ | $\lvert d\delta\rvert$ | Passing weight |
| --- | ---: | ---: | ---: | ---: | --- |
| $(-7/4,13/8)$ | 43 | 7 | 18,361 | 2,989 | $d$ |
| $(-2,0)$ | 6 | 44 | 2,562 | 18,788 | $t$ |

Choosing one successful weight from each row would fabricate a simultaneous success. The [finite calculation](readings.py) compares 2,241 insertions over 747 prime and endpoint pairs, including one miss per pair. It finds [93 cases](../verification/bsd-cell-loss/readings.txt) with this pattern. The [earlier example](../bsd-grid-split/BYjStart.lean#L31) supplies the distinction between the free point and the root. Finite calculations supply no Lean premises and settle no eventual estimate.

## Reproduction

Run from the parent directory. The build and replay share the 9,536 MiB Lean guard. They require the project compiler, base archive, [staging patch](../audit/direct-cycle.patch) and pinned local predecessor inventories.

~~~sh
python3 -B audit/datum_lock.py
python3 -B audit/test_datum_lock.py
python3 -B thermodynamics/test_thermal.py
python3 -B bsd-common-sign/test_common_sign.py
python3 -B bsd-cell-loss/check_cell_loss.py --build
python3 -B bsd-cell-loss/replay_checked.py
python3 -B bsd-cell-loss/check_cell_loss.py --inventory
python3 -B bsd-cell-loss/review_cell_loss.py
python3 -B bsd-cell-loss/test_cell_loss.py -v
python3 -B bsd-cell-loss/readings.py
~~~

The [incremental build](../verification/bsd-cell-loss/build.txt) completed the 12 new modules. The [fresh replay](../verification/bsd-cell-loss/replay.txt) checked all 2,930 compiled modules, compared the three binder domains of both public entries against polar_select and rejected a corrupted proof of byo_return. It replayed 12,983 declarations including the closed instance and recorded 10,269 entire theorem statements. The independent general check covered 9,731 declarations and 7,828 theorems without Nat or the field model. The 7 new definitions and 19 new theorems are all included. The direct proof reaches 3,883 declarations, with no use of BUFree, BUChain, BUAdvance, BUIndependent, BOThin, BOFades, BUClaim or BUBSD. The combined theorem also includes earlier conditional results mentioning the conjecture.

The [inventory](../verification/bsd-cell-loss/summary.json) lists 2,976 source files, 82 inherited host declarations and 14 project primitives. Lean still supplies types, propositions, binding, predicate quantification, reduction and kernel checking. The [upstream checks](../verification/bsd-cell-loss/upstream.txt) cover the datum lock, 7 lock tests, 134 thermodynamics tests and 13 predecessor tests. All 14 [package tests](../verification/bsd-cell-loss/tests.txt) passed, including checks for added premises, missing statement components, changes to predecessor declarations and the distinction between a fresh cell and a full extension. The [separate inventory check](../verification/bsd-cell-loss/inventory.txt) matched the saved replay and source hashes.
