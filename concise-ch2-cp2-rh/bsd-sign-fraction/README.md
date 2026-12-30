# What a negative entry forces at any depth

Fix an equation and a depth. [bu_mask](../bsd-general/BUMask.lean#L25) fixes the mask up to row agreement. For a nonzero mask, the [existing reading](../bsd-general/BUReading.lean#L20) gives a layer $G$ at that depth, fixes the projective count and identifies agreement of the complete signed totals with equality of depths. [bfr_fraction](BFrFraction.lean#L22) proves an equivalence on that row.

* There is one $d>0$ with $G(d)<0$.
* There are fixed positive counts $u,v$ such that beyond every starting cut there is **one** positive endpoint $m$ satisfying both
  $m^2\le uC_G(m)$ and $A_G(m)\le vC_G(m)$.

Here are the readings, with the notation expanded for clarity.

$$
P_G(m)=\sum_{a=1}^m |G(a)|,\qquad
T_G(m)=\sum_{a=1}^m (m+1-a)G(a),\qquad
A_G(m)=T_{|G|}(m),\qquad C_G(m)=A_G(m)-|T_G(m)|.
$$

The [original tests](../bsd-cancellation/BClLate.lean#L21) already measure this loss and these two inequalities. [bcl_forced](../bsd-cancellation/BClForced.lean#L60) identifies the loss as twice the smaller of the two sign totals and proves agreement across readings. The previous [depth-zero equivalence](../bsd-negative/BNgGrowth.lean#L70) uses the unmodified coefficient. At general depth [bng_growth](../bsd-negative/BNgGrowth.lean#L24) already gives a quadratic lower bound along arbitrarily late cuts and eventual domination of each fixed linear bound. The new part is the **simultaneous comparison to the entire absolute total** at arbitrary depth.

The [general internal BSD equality](../bsd-general/BUClaim.lean#L26) remains open. These results do not establish either general implication between independence and fading.

## What the same grid already determines

[bfr_earlier](BFrFraction.lean#L45) starts with one positive loss at $m$ on layer $i$. Every layer $j\le i$ has positive loss at that very $m$. Each such layer has both late bounds. The constants and the later witnessing endpoints may depend on the layer.

[bfr_grid](BFrGrid.lean#L23) starts from the projective count $N$ at a retained prime $p$. Whenever a nonnegative count $b$ satisfies

$$
1+p+i\le N+b,\qquad i^2+b^2<p,
$$

the preceding conclusion holds with $m=p^2$. Indeed $G_i(p)=1+p+i-N\le b$. If this value is nonnegative, [bng_square](../bsd-negative/BNgSquare.lean#L22) forces $G_i(p^2)<0$. The positive unit and that negative entry imply positive loss. The proof also covers $G_i(p)<0$ directly. It supplies no general assertion that a prime passing these comparisons exists at every depth.

For $y^2=x^3-x$ the grid at $11$ has $N=12$. Take $i=2$ and $b=2$. Then $14=12+2$ and $8<11$. The [finite check](../verification/bsd-sign-fraction/readings.txt) gives the following signed readings at the shared cut.

| Depth | $G(11)$ | $G(121)$ | $A(121)$ | $T(121)$ | $C(121)$ |
|---:|---:|---:|---:|---:|---:|
| 0 | 0 | −11 | 7476 | −238 | 7238 |
| 1 | 1 | −10 | 17581 | 6517 | 11064 |
| 2 | 2 | −8 | 39201 | 30085 | 9116 |

This checks the finite arithmetic. No independent directions have been assumed or extracted from this table.

## Which information does the count lose?

On $y^2=x^3+8$, [the existing pair](../bsd-cancellation/BClPair.lean#L38) gives opposite answers to the first freedom test. The following [finite reading](../verification/bsd-sign-fraction/readings.txt) uses $p=5$, $i=1$, $N=6$ and $b=1$. It meets the two grid comparisons. The [original scan](../number-theory/CountDivisorRead.lean#L19) retains both a count and a sum of positions.

| Point marked | Cell | Surviving count | Sum of remaining positions | $G(5)$ | $G(25)$ | $C_G(25)$ |
|---|---:|---:|---:|---:|---:|---:|
| $(-2,0)$ | 4 | 4 | 60 | 1 | −4 | 348 |
| $(-7/4,13/8)$ | 8 | 4 | 56 | 1 | −4 | 348 |
| $(-7/4,-13/8)$ | 23 | 4 | 41 | 1 | −4 | 348 |

The first point fails the freedom test. The second supplies a free direction. In the table the position sum separates even the two signs of the second point. A different position sum alone does not certify a new independent direction. The [actual test](../bsd-general/BUSpan.lean#L41) looks at every new position in the span over the fixed predecessor.

## How the proof keeps one row

1. [bnp_power_pick](../bsd-prime-signs/BNpPower.lean#L19) supplies a negative entry on a positive prime power $d=p^a$. Put $R(j)=G(j)$ when $p$ does not divide $j$, and zero elsewhere. [bfr_power](BFrPrime.lean#L64) identifies this with the restriction to indices coprime to $d$. The prime is extracted from the given sign. The restriction has no adjustable entries.
2. [bfr_prime](BFrPrime.lean#L24) transfers a bound $P_R(m)\le k m$ on a prefix through $N$ to $P_G(m)\le c_0 k m$ on the same prefix. A second multiplier $t$ works for every lower cutoff $b$. There is an output cutoff chosen before $N,k$ such that a bound on $[b,N]$ gives a bound with multiplier $t$ from the output cutoff through $N$. See the [prefix](BFrBase.lean#L21) and [interval](BFrTail.lean#L21) quantifiers.
3. The transfer uses the existing prime column twice. Inserting blanks at spacing $p$ takes the first sum at $m$ to the first sum at the quotient of $m$ by $p$ by [bfr_floor](BFrStride.lean#L21). Removing the multiples of $p$ after a divisor pass contributes a first difference with that spacing. For a retained prime the original column and its opposite compose at spacing $p^2$. The displacement there is bounded by $p^2-2$ by [be_trace](../bsd-omission/BETrace.lean#L63). This spare unit after accounting for the second stride permits [bfr_tail_upgrade](BFrUpgrade.lean#L44) to lower the initial multiplier one step at a time while moving the cutoff. For an omitted prime the original column already vanishes at multiples.
4. [bmd_uniform](../bsd-depth-mass/BMdUniform.lean#L26) supplies fixed $k>0$ with $n\le kP_R(n)$ arbitrarily late. Put $D=2d$ and $L=(c_0+tk)D^2$. [bfr_pair](BFrPair.lean#L22) obtains arbitrarily late $n$ for which
   $n\le kP_R(n)$ **and** $P_G(Dn)\le L P_R(n)$.
   Picking separate witnesses to those bounds would lose the result.
5. To see why the pair exists, first bound the initial segment before a requested cutoff by a slope $r$. If $P_R(n)>rn$, test the larger slope $Dr$ through $Dn$. Success gives the pair by prefix transfer. Failure gives a new violation at an index at most $Dn$. On repetition the index stays below the initial index times the current slope. The [subquadratic first sum](../bsd-magnitude/BMagShift.lean#L101) rules out continuing this finite iteration past the bound in [bfr_stop](BFrStop.lean#L25). Thus each prefix supplies the pair or a cap. [bfr_stage](BFrStage.lean#L22) reduces a cap of slope $r+1$ to $r$ on a later interval, or again supplies the pair. Here the interval transfer works since $r+1\le Dr$. At slope one use the actual late peaks of $R$.
6. At $m=Dn$ the coprime identity $G(dj)=G(d)G(j)$ reverses signs on the retained positions. [bng_rough](../bsd-negative/BNgRough.lean#L97) and [bfr_loss](BFrLoss.lean#L23) give

$$
C_G(m)\ge A_R(2n)\ge nP_R(n)\ge n^2/k,\qquad
A_G(m)\le mP_G(m)\le DL\,nP_R(n)\le DL\,C_G(m).
$$

Thus $u=D^2 k$ and $v=DL$ work together. Conversely, a positive cut with $m^2\le u C_G(m)$ has nonzero loss, so [bng_cut](../bsd-negative/BNgCut.lean#L21) gives a negative entry in that prefix.

## Where the restrictive conjunctions occur

The [paper's rank comparison](../../papers/bsd-compact-dual/tex/main.tex#L325) evaluates a common span. For the internal question the identification of those evaluations needs proof. The [review](review_sign_fraction.py) follows theorem types and definition bodies separately from proof dependencies. The [report](../verification/bsd-sign-fraction/review.txt) prints all innermost joint statements for the original rank and growth predicates, with the full source hypotheses. The inventory has ten theorem statements and thirteen definitions directly mentioning the target. Each puts the target in an equivalence. This checks for missed explicit claims and leaves open what further deductions are possible. Four distinctions matter.

* [bcl_both](../bsd-cancellation/BClPair.lean#L54) realizes [BClPair](../bsd-cancellation/BClPair.lean#L38) on one equation. A free point and a dependent point pass the same two mark checks at common primes, with equal surviving counts and distinct position sums. The included [BCnSample](../bsd-center/BCnSample.lean#L37) relates fading to a separate mesh test. It supplies no proof of that mesh test. The example separates individual choices while the equation still has a free point.
* [bng_joint](../bsd-negative/BNgJoint.lean#L41) obtains independence from the [successive span checks](../bsd-paired-powers/BPySteps.lean#L43) via [bpy_chain](../bsd-paired-powers/BPySteps.lean#L79). The grid inequality supplies a sign. The new proof separates that sign calculation from the span checks. No choice of an independent chain enters the proof of [bfr_grid](BFrGrid.lean#L23).
* [bmv_meet](../bsd-moving-prime/BMvMeet.lean#L33) characterizes simultaneous independence **and** fading. Its reverse direction needs both. [bpf_independent](../bsd-prime-frequency/BPfReturn.lean#L24) tests smallness on a count of exceptions computed from the signed totals together with a cube. The argument of its smallness test differs from the row in [BOFades](../bsd-order/BOThin.lean#L27).
* [bmd_thin](../bsd-depth-mass/BMdPay.lean#L50) goes from signed decay and absolute peaks to both loss bounds with a particular multiplier. Our new equivalence shows exactly what the existential version of the two bounds detects. It detects a negative entry. On the axes [bul_axis](../bsd-uniform-loss/BUlAxis.lean#L21) already gives negative entries through arbitrarily high prescribed depths without a chain hypothesis.

Two other implications often look close. [bmc_pick](../bsd-depth-excess/BMcMark.lean#L63) starts with an independent chain. The first clause of [BUlCommon](../bsd-uniform-loss/BUlCommon.lean#L21) starts with fading. They do not supply each other’s premise.

The remaining quantity is $A_G(m)-C_G(m)=|T_G(m)|$. For [BOThin](../bsd-order/BOThin.lean#L20) each positive magnification $r$ must eventually satisfy $r|T_G(m)|\le m^2$ at **every** later cut. The bounds above give $|T_G(m)|\le (v-1)C_G(m)$ on selected cuts. They leave both the size of the remainder and the intervening cuts uncontrolled. The reverse implication from decay to a chain also remains open.

## Verification

[bfr_return](BFrReturn.lean#L60) starts with the unchanged input of [polar_select](../polarization/RHPolarSelection.lean#L46). It constructs [BFrResult](BFrReturn.lean#L22) before recording membership. [bfr_model](BFrModel.lean#L21) instantiates this same theorem in the closed model. All new imports are local. No new premises or changes to earlier Lean files are required.

All 26 new modules compiled with empty axiom reports for 48 theorems and seven definitions. The empty-kernel replay checked 9,504 theorem statements, including 7,063 in the general proof without the field model or Lean's natural numbers. It checked the three input domains against the anchor and rejected a corrupted copy of the return proof. The saved inventory also records the inherited foundation dependencies.

Run from the compact-dual project root, using the shared Lean guard. The build command fills the checked object cache. The replay checks its hashes and uses a new empty-kernel driver. The inventory, tests, finite checks and statement review read saved evidence.

```sh
python3 -B bsd-sign-fraction/check_sign_fraction.py --build
python3 -B bsd-sign-fraction/replay_checked.py
python3 -B bsd-sign-fraction/check_sign_fraction.py --inventory
python3 -B bsd-sign-fraction/test_sign_fraction.py -v
python3 -B bsd-sign-fraction/readings.py
python3 -B bsd-sign-fraction/review_sign_fraction.py
```

See the [build](../verification/bsd-sign-fraction/build.txt), [kernel replay](../verification/bsd-sign-fraction/replay.txt), [inventory](../verification/bsd-sign-fraction/summary.json), [negative controls](../verification/bsd-sign-fraction/tests.txt) and [datum audits](../verification/bsd-sign-fraction/audit.txt). Finite examples contribute no proof data.
