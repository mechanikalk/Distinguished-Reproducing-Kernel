# What can the same intervals tell us about rank?

**One independent direction suffices to make the double totals nearly linear on common intervals at any finite range of positive depths.** The slope and intercept are the actual first and second sums at each start. This gives no bound on the intercept.

[BOpResult](BOpReturn.lean#L24) states the precise quantifiers. [bop_return](BOpReturn.lean#L86) derives it from the original input of [polar_select](../polarization/RHPolarSelection.lean#L46). The general rank equality [BUBSD](../bsd-general/BUClaim.lean#L26) remains open.

## Where could a choice have entered?

The [two projected tables](../bsd-block/BBImage.lean) give the common cubic difference. The short equation, [line closure](../bsd-general/BUChain.lean#L19), and [growth test](../bsd-order/BOThin.lean#L20) specify the question we chose to ask of those tables. For a given equation [BIvJoint](../bsd-inversion/BIvJoint.lean#L24) fixes the coefficient reading up to row agreement and detects the depth at any prime. Once these are fixed there is no independent choice of signs or weights.

Write $G_i$ for the row after $i$ divisor passes on [BUCoeff](../bsd-general/BULocal.lean). In ordinary notation the two [scans](../bsd-order/BOScan.lean) are

$$
P_i(x)=\sum_{d=1}^x G_i(d),\qquad T_i(x)=\sum_{v=1}^x P_i(v).
$$

The [full definition of independence](../bsd-general/BUChain.lean#L19) updates the closed family after each choice. [bop_local](BOpLocal.lean#L23) uses the marks supplied by **one** advance. The depth of the row can differ from the depth of the advance. [bgr_marked](../bsd-bounds/BGrLinear.lean#L27) also gives a bound $|G_i(x)|\le Kx$ at each depth from that one advance. The bound $K$ can depend on the row.

## The restriction on one common class

Fix a finite depth bound $s$, positive magnification $m$, and positive interval length $n$. Start with **any** prescribed class of counts modulo a positive count. If the equation admits a positive independent depth, [bop_run](BOpRun.lean#L32) and [bop_result](BOpReturn.lean#L47) give one refinement $a\bmod u$ with $u>0$. For **every** start $z$ in that class, every $1\le i\le s$, every reading at depth $i$, and every $0\le j\le n$ both inequalities hold.

$$
mn^2 |G_i(z+j)|\le z+j,\qquad
m|T_i(z+j)-T_i(z)-jP_i(z)|\le z+j .
$$

No growth hypothesis is required. The modulus can depend on the finite requests. There is no assertion of one class working for infinitely many depths or lengths at once.

1. At almost every prime $p$, take the first live power $b$. [bop_local](BOpLocal.lean#L23) gives $p|G_i(b)|\le (p-1)b$. Positive depth gives the lower bound on the prime reading and the marks give the upper bound. When the prime reading is zero [bop_square](BOpSquare.lean#L20) handles the live square.
2. Let $U(t)$ denote the existing scan of ones through $t$ at indices sharing no prime with $t$. [bop_density](BOpDensity.lean#L21) gives $U(pt)=pU(t)$ for a repeated prime and $U(pt)=(p-1)U(t)$ for a fresh prime. [bop_pick](BOpPick.lean#L30) multiplies the first live powers of fresh primes of $t$ outside a prescribed support $h$. It gives a live $d$ with $t|G_i(d)|\le d\,U(th)$. The support of $d$ is controlled even when a prime has to be squared.
3. [bop_choose](BOpFar.lean#L56) uses the earlier [density bound](../bsd-descent/BDsDensity.lean) to obtain any requested saving arbitrarily far out. [bop_slice](BOpSlice.lean#L32) applies the linear bound to the coprime cofactor. This gives $m|G_i(dq)|\le dq$ for every positive $q$ coprime to $d$. The same $d$ is [active](../bsd-slices/BSlActive.lean). Its restricted totals retain the original later growth tests and the conditional opposite-sign conclusion from [bmo_slice](../bsd-moments/BMoLaw.lean). The latter still requires a successful next pass.
4. At offset $j$ impose $z+j\equiv d\bmod d^2$. The cofactor is then $1$ modulo $d$. Choose $d$ avoiding all primes of the previous modulus. [bop_block](BOpBlock.lean#L45) uses the existing [Chinese remainder theorem](../number-theory/CountCRT.lean) to retain every earlier restriction. [bop_together](BOpTogether.lean#L22) repeats this for successive depths, using agreement of every representative at that depth. The spacings may differ across offsets and depths. The final class of starts is common to all. [bop_line](BOpLine.lean#L65) sums the errors twice.

## What happens when we impose the earlier prime checks too?

Keep the same $A,B,h$ and any dyadic threshold allowed in [BExResult](../bsd-excursion/BExReturn.lean#L39). The following deduction uses two clauses of the returned conjunction.

* [bex_checks](../bsd-excursion/BExChecks.lean#L40) with [bmo_reach](../bsd-moments/BMoBridge.lean#L78) gives the first independent direction exactly when all the specified prime checks hold.
* Apply [the last clause of BOpResult](BOpReturn.lean#L37) at $j=1$. That single direction supplies the active slices and the simultaneous intervals for **every** finite depth bound.

Consequently adjoining all these slice and interval conclusions to the earlier prime checks still gives a condition equivalent to the first independent direction. The converse just projects out the earlier checks. This deduction concerns the interval errors, without assuming an estimate for their starting values. The [ordered test](../bsd-excursion/BExReturn.lean#L46) still asks for fresh choices over each updated family.

## Can a large total hide between the starts?

[The sampling proof](BOpSample.lean#L25) applies to each row satisfying the linear bound, including the unmodified input by [bgr_linear](../bsd-bounds/BGrLinear.lean#L45) and the empty chain. For this row the original test is equivalent to the following.

> For each positive magnification $l$, some residue class of positive modulus satisfies $l|T_i(x)|\le x^2$ at every sufficiently late index $x$ in the class.

The class and cutoff may change with $l$. They must be fixed before ranging over the late indices. The proof first sets $l=20m$. For a class of modulus $u$, [bop_cover](BOpCover.lean#L22) brackets every late $x$ by consecutive starts $z\le x\le y=z+u$ with $u\le z$. Up to $y$ the [error from the actual slope](BOpChord.lean#L21) is at most $Kyu^2$. Once $z\ge lKu^2$, each scaled error costs at most $y^2$. With both endpoint totals also bounded after scaling, [bop_between](BOpBetween.lean#L19) bounds the scaled intermediate total by $5y^2$. Since $y\le 2x$, [bop_price](BOpPrice.lean#L21) and cancellation give $m|T_i(x)|\le x^2$.

This proof allows the very classes constructed above. Conversely a successful full test works on every such class. What else does the conjunction buy? Under a successful later pass the earlier [interval theorem](../bsd-crossing/BCrReturn.lean#L24) supplies arbitrarily late intervals of length $u$ where the required bound holds. Each contains a member of the class. This yields arbitrarily late good starts. The sampling proof needs **every** sufficiently late start in one class for each scale.

## A finite distinction on one equation

For $y^2=x^3-x+1$, use $z=59$, $n=2$, $m=2$. The [finite checks](test_examples.py) use the existing [signed scans](../bsd-intersections/readings.py).

| Depth | Entries at 59, 60, 61 | First sum at 59 | Double totals at 59, 60, 61 |
| --- | --- | ---: | --- |
| 1 | $1,-1,-1$ | $-9$ | $-116,-126,-137$ |
| 2 | $2,0,0$ | $83$ | $2885,2968,3051$ |

Both rows obey both interval bounds here. At depth two the line is exact, yet $2\cdot2885>59^2$. This one interval separates the finite tests. It provides no counterexample to an eventual assertion and does not assert independence at either depth.

## Review of the conjunctions in Lean

The [statement index](review.py) follows theorem types and unfolds referenced definitions, excluding dependencies used only in proofs. In the [saved kernel](../verification/bsd-opposite/kernel.json.gz), 101 declarations reach both a direction predicate (`BUIndependent` or `BUAdvance`) and a growth predicate (`BOThin` or `BOFades`). The table groups the 15 declarations that do so without directly referring to another such declaration.

| Where the predicates first occur together | What the conjunction gives |
| --- | --- |
| [BUClaim and BUStep](../bsd-general/BUClaim.lean#L20) | The target and its stepwise form. The equivalence in `bu_step` does not supply either side. |
| [BLCompare](../bsd-affine/BLCompare.lean#L22), [BIvJoint](../bsd-inversion/BIvJoint.lean#L24) | Each test is preserved separately on the common reading. |
| [BBLayer](../bsd-block/BBLayer.lean#L33), [BSpTest](../bsd-spacing/BSpTest.lean#L22) | The growth test has an equivalent estimate. The independent choice gives bounds or marks. These clauses have different conclusions. |
| [BInSeed](../bsd-intersections/BInSeed.lean#L20), [BPoEight](../bsd-poles/BPoEight.lean#L32) | The selected cubic supplies a first independent choice and further restrictions on that example. |
| [bcn_marks and bcn_pick](../bsd-center/BCnMark.lean#L34), [bsp_pick and bsp_span](../bsd-spacing/BSpSame.lean#L80) | Marked cell counts constrain prime readings. A single enlargement already gives lists of arbitrary length in its span. |
| [bcn_sample](../bsd-center/BCnSample.lean#L43), [bop_slice](BOpSlice.lean#L32) | Active slices retain a growth test. Its truth still needs a proof. |
| [bex_checks](../bsd-excursion/BExChecks.lean#L40) | The simultaneous checks specified there characterize the first direction. |

All ten theorem types mentioning `BUBSD` directly have it on the left of an equivalence. The index guides the review. A proof from a new combination of theorems could still exist.

## What remains

The original forward direction needs the updated free choices to control the signed starting totals at the corresponding depth. Depth zero still requires the original growth estimate. In the reverse direction one must recover a full chain of successive free choices from the growth estimate. Changing representatives and asking for the same intervals across depths leave these questions open.

## Verification

The [guarded checker](check_opposite.py) pins the preceding [inversion inventory](../verification/bsd-inversion/summary.json), checks direct uses of earlier results, compares the original binders, and audits the use of the closed model. The inherited checker applies the existing [direct cycle patch](../audit/direct-cycle.patch) to temporary copies of two shear proofs. The locked datum sources remain unchanged.

The [successful replay](../verification/bsd-opposite/replay.txt#L5518) checked 9,979 declarations and 7,816 theorem statements and rejected a corrupted proof of `bop_return`. All 27 new declarations reported no axiom dependencies. The [general proof](../verification/bsd-opposite/summary.json) uses 6,727 declarations without Lean natural numbers or the field model. The [closed instance](BOpModel.lean#L21) uses `polar_closed`, whose concrete tower is indexed by Lean natural numbers.

The guard discarded and retried 12 inherited compilations. It also stopped the first kernel process after it reported results. We discarded that driver output, checked the source, patch, compiler, flags, imports and object hashes of all 1,323 freshly rebuilt modules and ran the driver again in a new directory under the same guard. The log includes both attempts. The inventory comes from the successful retry.

Run from the parent directory. The inventory command compares saved evidence. The replay command rebuilds the full closure and checks it in the empty kernel.

```sh
python3 -B bsd-opposite/check_opposite.py --build
python3 -B bsd-opposite/check_opposite.py --replay
python3 -B bsd-opposite/check_opposite.py --inventory
python3 -B bsd-opposite/test_opposite.py -v
python3 -B bsd-opposite/test_examples.py -v
python3 -B bsd-opposite/review.py
```
