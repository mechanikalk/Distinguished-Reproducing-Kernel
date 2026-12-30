# What the same prime and the same signed totals force

**[BUBSD](../bsd-general/BUClaim.lean#L26) remains open.** The datum fixes the amount of cancellation at each cut. It also permits two different points with opposite answers to the freedom test to satisfy the same two local conditions together at primes producing cancellation. The distinction between their positions survives in the original readout.

[The entry theorem](BClReturn.lean#L64) takes the original input of [polar_select](../polarization/RHPolarSelection.lean#L46). It constructs [BClResult](BClReturn.lean#L22) before invoking the recording rule. [The closed model](BClModel.lean) instantiates that theorem. All measurements below use the existing mask, coefficient, divisor passes and scans. The auxiliary predicates in this directory state relations between these measurements.

## Which choices matter?

* [bu_mask](../bsd-general/BUMask.lean) already fixes the mask up to row agreement. [bu_reading](../bsd-general/BUReading.lean#L20) supplies a reading at each depth. Two readings of the same coefficient agree on all double totals exactly when their depths agree. [bo_total_iff](../bsd-order/BOBack.lean#L63) recovers the rows from those totals.
* [bcl_forced](BClForced.lean#L60) goes through **every** admissible mask for the same equation, every representative of the depth, and every positive cut. The total of the magnitudes, the magnitude of the signed total and the difference agree across all choices. It also identifies that difference with twice the lesser sign total. No sign choice, selected point or estimate enters this identity.
* The older [sampling proof](../bsd-center/BCnSample.lean#L43) asks for independence or an advance. [bcl_sample](BClCenter.lean#L21) uses the collision estimate for the same layer and needs neither premise. This proves that a test on selected cuts is equivalent to the original test. It leaves the truth of either test open.
* [bcl_marks](BClCenter.lean#L54) drops the positive-depth and advance requirements from [bcn_marks](../bsd-center/BCnMark.lean#L35). The actual layer and a list of that length suffice. Away from a finite support, every prime entry has magnitude at most $p-1$. A nonzero multiple of $p$ has magnitude at least $p$. [bcl_small](BClCenter.lean#L36) combines those facts at the same prime.

## The two points

Use the cubic $y^2=x^3+8$ and [the existing points](../bsd-long/README.md) $P=(-7/4,\pm13/8)$ and $R=(-2,0)$. The point $P$ supplies the first independent direction. The point $R$ fails the first freedom test.

[bcl_both](BClPair.lean#L54) proves the following conjunction. Fix **any** depth-one reading and any positive count whose prime divisors should be avoided. There is **one retained prime** outside that support with all these properties.

1. The original coefficient at that prime is zero. Its square gives the sign and cancellation conclusions below for both layers.
2. The two one-point lists each pass the existing [long sum](../bsd-long/BLongMark.lean) and [center mark](../bsd-center/BCnMark.lean) conditions there.
3. Their remaining counts agree, while the second entries of their [paired reads](../bsd-tail/BARead.lean#L20) differ.

The equalities compare the counts only. Replacing the paired read by its count discards a distinction that the datum supplies. Agreement on the pass conditions therefore cannot classify a proposed point as free. The rank question concerns the **existence** of an independent chain and survives this example.

## What cancels

For a layer $G$ write $T_G(m)=\sum_{j=1}^m(m+1-j)G(j)$ for the existing double scan. Write

$$
P(m)=\sum_{j=1}^m |G(j)|,\qquad
A(m)=T_{|G|}(m),\qquad C(m)=A(m)-|T_G(m)|.
$$

Here $A(m)$ denotes a total, distinct from the cubic parameter $A$. In Lean [BClLoss](BClLate.lean#L21) reads all three values at the same endpoint and expresses the subtraction by addition. For sign totals $U,V$ the identities $A=U+V$ and $T_G+V=U$ give $C=2\min(U,V)$.

Let $F$ be the original coefficient and let $p$ be a retained prime with $F(p)=0$. Put $d=p^2$.

* [bcl_flip](BClDilationBase.lean#L29) gives $F(dm)=-pF(m)$, even when $p$ divides $m$. [bcl_one](BClDilation.lean) proves that after one divisor pass the sign is still reversed and the magnitude cannot decrease. A zero is compatible with either sign.
* [bcl_save](BClSave.lean#L42) compares the positive and negative contributions twice. The mapping $i\mapsto di$ preserves distinct inputs. The two scans then give **$C(dn)\ge A(n)$ for every positive $n$** on both layers.
* [bcl_select](BClAt.lean#L57) supplies such a prime for every nonsingular equation with $A=0$ or $B=0$, even after intersecting with any condition already proved outside a finite support. The [first family](BClAxis.lean) uses a prime away from the class one modulo three. The [second family](BClZero.lean) uses a prime at which minus one has no square root. The auxiliary support restricts the witness prime only. The coefficient keeps its original mask.

### A fixed proportion

Fix $D=2d$ and $L=D^3$. For each of the two layers there are arbitrarily large $m$ with $A(m)\le L C(m)$. For the original row one positive count $K$ works with the **same** $m$ and $C(m)$ to give $m^2\le K C(m)$. The two layers need not attain these bounds at the same cuts.

Here is the finite calculation behind [bcl_often and bcl_fraction](BClOften.lean). At the original layer [bcl_witness](BClWitness.lean) obtains a fixed $k$ and arbitrarily late starts with $n\le kP(n)$. [bcl_stop](BClStop.lean) follows the multiples of $D$ until $P(Dn)\le D^2P(n)$. Otherwise the ratio to the square cannot fall below its starting comparison, contradicting the existing [first-sum bound](../bsd-magnitude/BMagShift.lean#L101). The linear comparison persists during this search. At $m=Dn$ the [bounds](BClBounds.lean) now give

$$
 nP(n)\le A(2n)\le C(m),\qquad
 A(m)\le mP(m)\le D^3 nP(n),\qquad
 m^2\le D^2 k nP(n).
$$

At depth one the entry at one supplies a start with $k$ allowed to vary. Only the bound with $L$ survives uniformly. The proof uses no growth or rank assumption on either layer.

### What remains

The [actual test](../bsd-order/BOThin.lean#L20) asks that for every fixed positive magnification $k$, eventually **every** cut satisfy $k|T_G(m)|\le m^2$. A lower bound on $C(m)$ at arbitrarily late cuts leaves the residual $A(m)-C(m)$ uncontrolled at that scale. At present the two local tests do not decide the freedom of a point, and the proved cancellation does not decide the growth test. The missing step is still a proof of the equivalence for each depth of each nonsingular equation.

## Review of the existing conjunctions

The [checked dependency index](../verification/bsd-cancellation/review.txt#L1) traces the point test and local coefficient back to the same cubic error. It finds 139 statements or definitions whose expanded types involve both independence and the smallness test. This count includes implications and equivalences. Here are the most relevant quantifiers.

| Statement | What it actually supplies |
| --- | --- |
| [bu_step](../bsd-general/BUClaim.lean#L37) | The exact obligations are smallness of the original row and, at every step, equivalence of smallness after the next pass with an available advance. |
| [bsz_bridge](../bsd-saturation/BSzLaw.lean#L62) | The residual test is equivalent to the full claim. The right side of the equivalence is still to be proved. |
| [bam_joint](../bsd-amplification/BAmJoint.lean#L25) | Independence at the next depth gives a common selection. The last conjunct at [line 57](../bsd-amplification/BAmJoint.lean#L57) is an **equivalence** between fading and another bound on that selection. It supplies neither side outright. |
| [bsim_test](../bsd-simultaneous/BSimTest.lean#L22) | With a free point it gives a test at the next depth. The bound must hold uniformly over the indicated choices. |
| [bcl_both](BClPair.lean#L54) | At depth one the simultaneous prime tests and the cancellation estimates apply even to the singleton whose point fails the freedom test. |

The [proof dependencies](../verification/bsd-cancellation/review.txt#L275) track the change in assumptions. The two center proofs shed the point-selection hypotheses. The exact identity and the cancellation bounds use neither target predicate. The combined return theorem also carries the older equivalences, which explains why the symbol `BUBSD` occurs in its dependencies. None of these checks rules out a different derivation.

## Verification

Run from the parent directory.

~~~sh
python3 -B bsd-cancellation/check_cancellation.py --build
python3 -B bsd-cancellation/replay_checked.py
python3 -B bsd-cancellation/check_cancellation.py --inventory
python3 -B bsd-cancellation/test_cancellation.py -v
python3 -B bsd-cancellation/readings.py
python3 -B bsd-cancellation/review_cancellation.py
~~~

The guarded replay checks the compiler, flags, patched sources, direct import signatures and object hashes before starting a fresh kernel driver. A fresh compilation and replay together can also be run with `python3 -B bsd-cancellation/check_cancellation.py --replay`. The Python readings are separate finite diagnostics and supply no proof data.

The [incremental builds](../verification/bsd-cancellation/build.txt) used the shared 9,536 MiB guard. One interrupted object for `BClAt` was discarded and rebuilt. The saved incremental transcripts omit the initial compilation of `BClWitness`. The [fresh replay](../verification/bsd-cancellation/replay.txt#L8) includes that proof and verified all 1,779 compiled modules. It checked the three domains against `polar_select`, replayed 10,789 declarations in an empty kernel and rejected a corrupted proof. The general proof has 7,537 declarations including 6,081 theorems without Lean natural numbers or the field model. See the [inventory](../verification/bsd-cancellation/summary.json), [tests](../verification/bsd-cancellation/tests.txt), [datum checks](../verification/bsd-cancellation/audit.txt) and [finite checks](../verification/bsd-cancellation/readings.txt).
