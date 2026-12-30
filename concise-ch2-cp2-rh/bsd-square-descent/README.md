# What one more fading divisor pass forces

The [general internal BSD equality](../bsd-general/BUClaim.lean#L20) remains open. [BYvCore](BYvCommon.lean#L50) gives a bound on gaps between successful runs at the preceding depth. [BYvJoint](BYvFace.lean#L66) compares the runs and the point test using the same prime and the same earlier row.

## What the datum fixes and what the question chooses

The short equation, line closure and double sum specify the question in [BUClaim](../bsd-general/BUClaim.lean#L20). I found no proof that the two return laws single out these particular observations. Once the question is fixed, the following tests constrain **one** candidate.

* [bu_mask](../bsd-general/BUMask.lean) and [bu_reading](../bsd-general/BUReading.lean#L35) fix the mask and the readings up to row agreement. Equality of the full double totals is equivalent to equality of depths. [bo_replace](../bsd-order/BOThin.lean#L50) lets us test any representative of that depth. Choosing a different representative cannot change fading.
* At any retained prime $p$, let $c_p$ count the affine hits. [The prime identity](../bsd-general/BUReading.lean#L30) gives $G_i(p)=p+i-c_p$. Thus $p+i-G_i(p)=c_p$ at **every** depth. [byg_fixed](../bsd-grid-gains/BYgFixed.lean#L22) preserves even the grid and radius. A simultaneous comparison of these counts leaves the depth shift cancelled.
* A new cube face at step $i+1$ has $2^i$ occupied positions. [BQtFace](../bsd-prime-positions/BQtFace.lean#L23) requires every representative in the new face to give a point, a free extension of the same old family and an actual selection at depth $i+1$. Each representative gives the same extended span. These are alternatives for **one** insertion. [bu_fixed](../bsd-general/BUChain.lean#L72) keeps the depth unchanged through strict replacements.

Here are the implications checked in the [review](review_square_descent.py). Write $I_j$ for independence at $j$ and $F_j$ for fading at $j$, on the same equation and coefficient.

| Lean result | What it gives under its stated conditions |
| --- | --- |
| [bu_general](../bsd-general/BUGeneral.lean#L37) | The empty selection exists. For each mask the proof supplies $\mathrm{BUClaim}\leftrightarrow\mathrm{BUStep}$. The start bound is inside $\mathrm{BUStep}$. |
| [bpf_chain](../bsd-prime-frequency/BPfDepth.lean#L70) | This uses a genuine cube and applies $\mathrm{BOThin}$ to the row $\mathrm{BPfFew}$ built from a matching test. [bpf_depth](../bsd-prime-frequency/BPfDepth.lean#L50) shows that this test detects equality of depths. The BSD bound would apply $\mathrm{BOThin}$ to $G_i$ itself. |
| [bmv_meet](../bsd-moving-prime/BMvMeet.lean#L33) | The joint witness is equivalent to $I_j\land F_j$. The witness itself includes a bound at every sufficiently late endpoint. |
| [byu_meet](../bsd-signed-window/BYuMeet.lean#L45) | The face and sign test is equivalent to $I_j$ together with negative prime powers beyond every finite exclusion. The sign clause has no $j$. |
| [byv_extract](BYvFace.lean#L33) | [byu_extract](../bsd-signed-window/BYuMeet.lean#L32) finds an occupied position and takes the selection already required there. It uses no estimate from the aligned blocks. |
| [byv_joint](BYvFace.lean#L72) | Under $F_j$, the full face with the new blocks is equivalent to $I_j$. Building it uses both $F_j$ and $I_j$ in [byv_face](BYvFace.lean#L40). |

The [paper's finite rank theorem](../../papers/bsd-compact-dual/tex/main.tex#L324) starts with a common span. Its [BSD application](../../papers/bsd-compact-dual/tex/main.tex#L614) needs the local identifications to preserve the same global multiplicity. No external identification is required to state or check the missing comparison $I_j\leftrightarrow F_j$ in Lean.

## The signed increment

Fix a nonsingular short integral equation, its [mask](../bsd-general/BUMask.lean) and its actual coefficient row $F=\mathrm{BUCoeff}(A,B,h)$. At depth $i$, let $G$ be **any** representative of the $i$ divisor passes on $F$. The existing [reading](../bsd-general/BUReading.lean) and [replacement theorem](../bsd-order/BOThin.lean#L50) fix its double totals up to row agreement. For ordinary coordinates write

$$
D G(a)=\sum_{d\mid a}G(d),\qquad
P G(a)=\sum_{d\mid a,\ d<a}G(d),\qquad
T_G(n)=\sum_{a=1}^n(n+1-a)G(a).
$$

Restoring the last term of the same scan gives the exact equality
$T_G(t)+T_{PG}(t)=T_{DG}(t)$ at every endpoint by [bin_add_total](../bsd-intersections/BInPass.lean#L47).
The increment includes all proper divisors, with their actual signs. In particular at a prime the only proper divisor is the unit. The prime increments alone give no estimate here on the signed contribution of the composites.

**Assume fading at depth $i+1$.** For every positive integral magnification $m$, there is a cutoff $b$ such that **for each** positive $c\ge b$ there is an $n$ satisfying

$$
 c<n\le c(c+1),\qquad
 m\max\{|T_G(t)|,|T_{PG}(t)|,|T_{DG}(t)|\}\le t^2
 \quad(n\le t\le n+2\lfloor\sqrt n\rfloor).
$$

The upper bound $c(c+1)$ is on the start $n$. [BYvThree](BYvThree.lean#L22) exhibits all three totals at the same $t$. [byv_common](BYvCommon.lean#L20) obtains the increment bound by asking for twice the precision on the other two readings. The earlier first-sum bound comes from [bcv_first](../bsd-collisions/BCvFirst.lean) on this row. [bdv_local](../bsd-depth-return/BDvFlat.lean) derives its local variation bound from the very fade being studied.

## Why the interval cannot be missed

[byv_read](BYvRoom.lean#L22) obtains one positive count clearing all denominators in the following two finite scans. The fractions here describe the cleared operations, which are the existing incidence arithmetic in Lean.

$$
 H_t=\sum_{d=1}^t\frac1d,\qquad
 S_t=\sum_{d=1}^t\frac{T_G(d)}{d(d+1)(d+2)}.
$$

1. [byv_span](BYvSpan.lean#L24) works for any fixed positive $k$ and any common clearing with $2H_N<k(H_N-H_c)$. For all sufficiently late intervals, the existing signed [area bound](../bsd-harmonic-sign/BHsArea.lean) gives $6km|S_t|\le H_N$ for every $t\le N$. The zero prefix is handled explicitly. No independently selected endpoint is needed for this bound.
2. Try $j=m$ and $j=-m$. If $jT_G(d)+d^2<0$ throughout $(c,N]$, then $H_t+6jS_t$ cannot increase there, since $(d+1)(d+2)\le6d^2$ for positive $d$. The [finite search](BYvSearch.lean#L28) retains both cutoffs. [byv_compare](BYvCompare.lean#L22) would give $k(H_N-H_c)\le 2H_N$. Thus each sign succeeds somewhere in that same interval.
3. The two endpoints can occur in either order. The step of the double total is the first sum. Its bound prevents a jump across the whole square comparison. [byv_cross](BYvCross.lean#L19) walks between the witnesses and finds **one** endpoint satisfying both inequalities.
4. At $N=c(c+1)$, the $c$ readings from $jc+1$ to $(j+1)c$ contribute at least $1/(j+1)\ge 1/(2j)$. [byv_blocks](BYvBlocks.lean#L41) pairs these blocks with $1\le j\le c$. The gap is positive and $H_c\le2(H_N-H_c)$, so $k=8$ suffices. [byv_runs](BYvRuns.lean#L22) then gives a run from a start in the interval with length any fixed positive multiple of $\lfloor\sqrt n\rfloor$. The constants are proof choices.

## Intersections on one prime

Once $n$ is fixed, [byv_align](BYvAlign.lean#L22) works simultaneously for every spacing $1\le d\le\lfloor\sqrt n\rfloor$. The next multiple $a$ of $d$ satisfies $n<a\le n+d$, so every offset $0\le j\le d$ lands at $a+j$ inside the run. The same start $n$ works for all these spacings. The aligned multiple may depend on $d$.

[byv_grid](BYvGrid.lean#L32) takes $c=d^2$. Outside one finite exclusion depending on $m$ and the row, every prime $p$ works for **every** positive multiple $d$ of $p$. This includes $p^2$ and all products containing $p$. For each such $d$ there is a block with the three bounds. Its endpoints are allowed to depend on $d$. The shifted endpoints preserve the offsets modulo $d$. No equality between a grid position and the value of a total at that offset is assumed.

[byv_face](BYvFace.lean#L40) uses the actual independent extension and the actual successor fade. It fixes the two faces before the precision, sign depth and finite exclusion. A single prime then gives the full face, the earlier signed tests from [BYuHit](../bsd-signed-window/BYuJoint.lean#L24), and the blocks above. [byv_extract](BYvFace.lean#L33) recovers independence from the point and replacement clauses of the face alone. The block estimates use no independent direction in their derivation. They cannot be cited as a proof that those replacement clauses hold.

## What remains

[bu_step](../bsd-general/BUClaim.lean#L37) requires the original coefficient to be thin and, at every actual layer, the equivalence between a free extension and thinness of the next layer. A successful run in every sufficiently late interval still leaves some endpoints unchecked. The assumed fade in BYvCore and BYvJoint remains visible in their statements.

A [finite check](test_descent_examples.py) on $y^2=x^3+5x$ illustrates the distinction. At $m=10$ all three inequalities hold from 463 through 505, with the run continuing through 569. At 570 the three totals are 5,466, 27,085 and 32,551. The last exceeds $570^2/10=32,490$. These are finite readings and establish neither an asymptotic failure nor a counterexample to BSD.

## Proof boundary and checks

[byv_direct](BYvDirect.lean#L20) and [byv_return](BYvReturn.lean#L24) start with the three input domains of [polar_select](../polarization/RHPolarSelection.lean#L46). The former returns the interval result. The latter also returns the joint comparison and the [prior results](../bsd-signed-window/BYuReturn.lean). Each proves its conclusion before recording it. [byv_model](BYvModel.lean#L21) instantiates the latter via the existing concrete model. This witnesses the starting conditions. It does not assert fading at every successor.

The new files import only local modules. The [inherited proof boundary](../DATUM-DRIVEN-LEAN-DEVELOPMENT.md#lean-is-the-checker) includes Lean types, propositions, connectives, induction, reduction and kernel checking. The general proofs use the project count and signed arithmetic. The separate closed model uses the existing concrete tower. No external BSD correspondence or independent foundation for the host rules is claimed. The [checker](check_square_descent.py) pins the preceding ledger and tests both direct and transitive suppliers. The [replay](replay_checked.py) verifies compiler, flags, source patch, imports and object hashes before checking the proof closure from an empty kernel.

Run these commands from the compact-dual root. The first two take the shared guard in sequence.

```sh
python3 -B bsd-square-descent/check_square_descent.py --build
python3 -B bsd-square-descent/replay_checked.py
python3 -B bsd-square-descent/check_square_descent.py --inventory
python3 -B bsd-square-descent/review_square_descent.py > verification/bsd-square-descent/review.txt
python3 -B bsd-square-descent/test_square_descent.py -v
```

The [workspace search](../verification/bsd-square-descent/search.txt) checks literal names in non-hidden Lean sources. The sole additional file mentioning independence is [BMkReturn](../bsd-remainders/marks/BMkReturn.lean#L30). It exhibits two marks distinguished by freeness on a family of curves. The [statement review](review_square_descent.py) expands the definitions used by joint tests and lists their named hypotheses. It includes the original target and reductions. A definition under an implication can express a requirement without supplying it. These checks guide inspection and cannot decide mathematical non-derivability.

### Results of tracing the conjunctions

The [source and kernel review](../verification/bsd-square-descent/review.txt#L58) follows definitions in elaborated theorem types and in the types of their named inputs. In this proof closure, 205 theorem statements and 168 definitions reach both a point or extension test and a fading or thinness test. The report includes the complete source statements so the reader can check which row, hypotheses and quantifiers they use. It also identifies the [generated match](../bsd-saturation/BSzStop.lean#L97) for the proper-divisor row and checks its sole owner.

* All [25 direct references to BUBSD](../verification/bsd-square-descent/review.txt#L264) in the audited statements and definitions occur in comparisons with other propositions. Of the [49 literal matches](../verification/bsd-square-descent/review.txt#L9) using the same depth name on the original coefficient, only BUClaim states the two tests directly as an equivalence. The literal match alone does not check binding or logical direction.
* [Seven clauses](../verification/bsd-square-descent/review.txt#L4) explicitly mention the original bound at zero. [BUStep](../bsd-general/BUClaim.lean#L32), [BKQuestion](../bsd-growth/BKGrowth.lean#L59), [BMoTest](../bsd-moments/BMoBridge.lean#L23) and [BRvTest](../bsd-recovery/BRvBridge.lean#L21) require the bound. [BMvResult](../bsd-moving-prime/BMvReturn.lean#L46) compares it with another test. [BMagResult](../bsd-magnitude/BMagReturn.lean#L31) and [BYqJoint](../bsd-square-mass/BYqJoint.lean#L23) use the signed bound as a hypothesis.
* The [direct proof](../verification/bsd-square-descent/review.txt#L352) of the run theorem has no dependency on BUIndependent. The [four checked conclusions](../verification/bsd-square-descent/review.txt#L394) make the point selection and the conjunctions visible. The only literal occurrence of the actual row, advancement at its depth and thinness of its successor together is BUStep.

The [guarded incremental build](../verification/bsd-square-descent/build.txt) covers the extension through the closed model. The 17 local modules add 23 theorems and eight explicit definitions. The [first guarded replay](../verification/bsd-square-descent/replay.txt) completed the kernel checks before its inventory step was interrupted. The [recovered inventory](../verification/bsd-square-descent/first-inventory.txt) checks the original kernel output and 3,103 fingerprints including the base sources and patch. The [summary](../verification/bsd-square-descent/summary.json) records the following dependency counts.

| Entry | Declarations | Theorems | Generated recursors |
| --- | ---: | ---: | ---: |
| Direct run result | 4,068 | 3,374 | 13 |
| Combined general result | 10,011 | 8,031 | 13 |
| With the closed model | 13,263 | 10,472 | 58 |

The general proof retains 82 inherited host declarations and 14 project primitives. The closed model adds the concrete realization and reaches 134 declarations in the Nat namespace. The [upstream checks](../verification/bsd-square-descent/upstream.txt) include seven datum tests, 134 thermal tests and 19 tests of the preceding signed-window package.

The [fresh guarded replay](../verification/bsd-square-descent/replay-resumed.txt) rechecked all 3,057 compiled modules, compared both general inputs with the locked datum, replayed the declarations in an empty kernel and rejected a corrupted proof of byv_return. Its kernel output agreed byte for byte with the first run. It also matched the saved inventory. The [separate inventory check](../verification/bsd-square-descent/inventory.txt) and [all 18 tests](../verification/bsd-square-descent/tests.txt) passed. These checks certify the stated conditional results. The proof of the general equality remains open.
