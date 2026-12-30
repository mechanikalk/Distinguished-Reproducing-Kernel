# What the signed divisor pass can hide

[The internal rank equality](../bsd-general/BUClaim.lean#L26) remains open.
The [public result](BPzReturn.lean#L23) applies to every nonsingular short
integral equation and every adjacent pair of depths. **If the next depth
fades and the current one fails, every fixed nonzero slice of the prime
cube must have large contributions of both signs that cancel.**
This includes both disjoint continuations selected by every actual independent
pick. The proof uses the gaps and signed prefixes of the
[existing divisor pass](../bsd-spacing/BSpMix.lean).

## Which conjunction matters

The [source review](CONJUNCTIONS.md) groups 31 definitions and theorem
statements where the two tests first occur together.

Use the same [error row](../bsd-general/BUGrid.lean) for the rational positions
and the prime counts. The [coefficient comparison](../bsd-inversion/BIvJoint.lean)
already fixes the signed row once its unit and prime relations are imposed.
Write $G=D^i F$ for that row after $i$ divisor passes.

* [bu_step](../bsd-general/BUClaim.lean#L37) asks for the initial growth bound
  and an equivalence between one more independent extension and fading
  after one more pass. [BUFree](../bsd-general/BUSpan.lean#L41)
  tests each new position against the entire preceding family.
* [bsr_match](../bsd-span-growth/BSrMatch.lean) identifies the conjunction
  of both growth rates and the witness of successive extensions with
  independence **and** fading. The rate on the selected positions is
  available [even inside one span](../bsd-span-growth/BSrSingle.lean).
  The complementary signed total must still supply its cancelling rate.
* [bcn_descent](../bsd-center/BCnDescent.lean) shows that if the next
  pass fades, the current pass fades precisely when the **signed** reciprocal
  mean tends to zero. We ask how much can be inferred using the signs
  in that same scan. No period, coefficient, decay exponent or sign is fitted.

## The calculation

In ordinary notation put

$$
T_G(n)=\sum_{d=1}^n(n+1-d)G(d),\qquad
P_d=\sum_{a=1}^d G(a)/a,\qquad W_n=\sum_{d=1}^n |P_d|.
$$

For any positive common multiple $l$ through $n$, the internal whole prefix
has value $lP_d$. Take its magnitude **after** adding the signed entries.
[bpz_fixed](BPzFixed.lean#L36) constructs the prefix, its signed sum,
the sum of magnitudes and its weighted counterpart. For fixed inputs
each is unique up to SameRow. All estimates hold for every allowed $l$.

Set $H_d=d\sum_{kd\le n,\ k\ge1}(n+1-kd)$ and $r_d=H_d-H_{d+1}$.
The [existing identity](../bsd-spacing/BSpAbel.lean) and
[new bounds](BPzBound.lean) give

$$
T_{DG}(n)=\sum_{d=1}^n r_dP_d,\qquad
|T_{DG}(n)|\le V_n=\sum_{d=1}^n r_d|P_d|\le nW_n.
$$

The same $r_d$ occurs on both sides. It lies between zero and $n$.
For $2d>n$ the first spacing is the only possible contribution and
$r_d=2d-n$. [bpz_gap](BPzGap.lean) gives $2d\le n+r_d$ everywhere.
For $n\ge4$, put $b=\lfloor n/4\rfloor$. The [quarter estimate](BPzQuarter.lean)
gives $n\le8b$ and $2r_d\ge n$ on the last $b$ positions.
[Induction on the original scan](BPzMass.lean#L30) gives

$$ n(W_n-W_{n-b})\le 2V_n. $$

If $16kV_n\le n^2$ eventually, the [same inequality](BPzScale.lean)
gives $k(W_n-W_{n-b})\le b$ there. The [finite initial bound](BPzEarly.lean)
is uniform in the clearing row. The [induction](BPzRun.lean) keeps
that row for every shorter prefix and gives $kW_n\le n+C_k$.
[Doubling the magnification](BPzLower.lean) absorbs the initial cost.

Write $L_n=V_n-|T_{DG}(n)|$. This is twice the smaller of the positive
and negative magnitudes of the weighted prefixes. The smaller sign can
change with $n$. [BPzLoss](BPzLoss.lean#L23) adds an upper bound on
the signed magnitude to the allowed error. The bound is universally
quantified, and the actual magnitude is allowed.

[The joint theorem](BPzLoss.lean#L76) gives

$$
W_n=o(n)\quad\Longleftrightarrow\quad V_n=o(n^2)
\quad\Longleftrightarrow\quad
T_{DG}(n)=o(n^2)\ \land\ L_n=o(n^2).
$$

Each little-o test means that for every positive count multiplier the
bound holds at all sufficiently late endpoints. The signed sum of
the prefixes is bounded by $W_n$, so [bpz_before](BPzEarly.lean)
also gives $T_G(n)=o(n^2)$ from any of these equivalent conditions.
The converse from $T_G(n)=o(n^2)$ alone is not asserted.

## Applying both readings to the same prime positions

[BPzAt](BPzLayer.lean#L23) always refers back to the two original depths
$i$ and $j=i+1$. At a nonzero coefficient the [slice proof](BPzLayer.lean)
uses both directions of [BSlActive](../bsd-slices/BSlActive.lean) at zero
and one additional pass. Thus a failure of descent from $j$ to $i$ would
force failure of the loss test on **each** such fixed slice. Thresholds
may depend on the slice.

At positive depth every [actual pick](../bsd-removal/BVPick.lean) recovers
the corresponding chain and list. [bcn_marks](../bsd-center/BCnMark.lean)
uses that list to obtain the remaining prime cells and the first nonzero
power of the prime outside a finite exception. [BPzMark](BPzLayer.lean)
keeps this whole assertion. For **every** fork, including this one, it
applies the comparison simultaneously on both branches with the same
enlarged product $u$ and depths $i,j$. The nonzero supports are disjoint
inside the old slice. They need not exhaust it.

For $y^2=x^3+8$, the [finite check](readings.py) finds $T_F(50)=-574$
and $T_{DF}(50)=0$. The two magnitudes at 50 are both $22396/91$.
At 145 the first total is positive and the next total is zero again.
These examples use the same fixed coefficient rules on both sides.
The [check](../verification/bsd-prefix-descent/readings.txt) also compares
144 full or sliced rows at every endpoint through 256, including both
choices of first prime power. It supplies no data to Lean.

## What is still open

The binding issue is to deduce an eventual bound from an independent
extension and conversely recover such an extension from a bound.
The signed implication at depth zero already requires $T_F(n)=o(n^2)$.
A single zero or a single large value cannot decide this. A counterexample
to the goal would require a nonsingular equation and a depth with exactly
one of the two original properties.

The extra quantities here read off potential cancellation. There is no
new premise in [bpz_return](BPzReturn.lean#L54), and no assertion that
independence forces the loss estimate. That estimate would suffice for
descent when the next pass fades. It is not a requirement of the original
question. The [ten direct mentions](../verification/bsd-prefix-descent/review.txt#L301)
of BUBSD in theorem statements are all equivalences. The [review of joint
conditions](../verification/bsd-prefix-descent/review.txt#L387) follows
definition bodies and separates the hypotheses in theorem statements from
the dependencies of their proofs.

## Verification

[bpz_return](BPzReturn.lean#L54) uses the three original inputs of
[polar_select](../polarization/RHPolarSelection.lean#L46). The proof records
the result after constructing it. The [closed model](BPzModel.lean)
instantiates the same theorem through polar_closed. Only that path uses
the concrete field model. The general proof uses 8,354 declarations
including 6,761 theorems, without Lean natural numbers or the field model.
This branch imports the [preceding proof](../bsd-span-growth/BSrReturn.lean)
and its dependencies. No external arithmetic library, fitted data or
proof table enters the new argument. The general inventory includes 82 host declarations, 14 project
primitives and 13 generated recursors. The underlying Lean kernel and
these inherited rules remain part of the foundation.

* The [guarded build](../verification/bsd-prefix-descent/build.txt) checked
  15 new modules and reported no axiom dependencies for 36 declarations.
* The [fresh replay](../verification/bsd-prefix-descent/replay.txt) verified
  the hashes of 2,216 compiled modules, compared the original inputs,
  replayed 11,606 declarations including 9,202 theorem statements and
  rejected a corrupted return proof.
* The [inventory](../verification/bsd-prefix-descent/summary.json) records
  the source and kernel hashes. The [tests](../verification/bsd-prefix-descent/tests.txt)
  check the proof dependencies, inherited records, review coverage and
  rejection of changed inputs. The [datum controls](../verification/bsd-prefix-descent/audit.txt)
  cover the lock and thermal examples separately.

Run from the project root. The second command checks the cached objects
from the first command and replays the full declaration closure in an
empty kernel under the shared guard.

```sh
python3 -B bsd-prefix-descent/check_prefix_descent.py --build
python3 -B bsd-prefix-descent/replay_checked.py
python3 -B bsd-prefix-descent/test_prefix_descent.py -v
python3 -B bsd-prefix-descent/review_prefix_descent.py
python3 -B bsd-prefix-descent/readings.py
```
