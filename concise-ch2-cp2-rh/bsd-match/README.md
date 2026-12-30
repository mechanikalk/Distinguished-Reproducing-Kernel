# Identifying the zero by one exchange

Consider the original line $Y=x+2$. It contains $W=(-2,0)$, $E=(1,3)$ and $G=(2,4)$. Measure the change of area from each live point to an unknown reference $s$. After dividing by the respective distances from $W$, agreement asks for

$$
\frac{-s}{3}=\frac{1-s}{4}.
$$

It selects $s=-3$ with common value $1$. The two coordinates determining the comparison come from [the original chord](../bsd/BSDChord.lean). The zero is recovered from the exchange. This still works with every other rational line through $W$ that has a point of nonzero ordinate.

## What is held fixed

[bm_return](BMReturn.lean) uses the original input of [polar_select](../polarization/RHPolarSelection.lean#L46). For each unit and turn it gives the selected prime and curve, an actual chord through $G$, partners for all rational points with nonzero ordinate and a realized prime order. [BMLaw](BMLaw.lean) fixes a single graph and midpoint observation for each such order **before** the reference, shifts and points vary. It compares three tests.

* [BMFit](BMFit.lean) uses two area changes, two distances and a common factor. It asks for no trace value, square root, eigenstate, particular reference or value of the common factor.
* [BSDOrderOne](../bsd/BSDOrder.lean) asks for zero trace with a live first coefficient in squared displacement.
* [BMRank](BMRank.lean) asks whether there is a sign over the reference whose retained states have a live Gram diagonal and vanishing two-by-two minors. The sign is held fixed within that test. Combining the two signs gives the separate [rank-two result](../bsd-identity/README.md).

The result equates existence of a common factor with each of the other two tests. It also identifies the factor. All three tests pass at the exhibited reference and fail at zero displacement.

## The comparison

Let $D_z(d)$ denote the shifted column area divided by $d$. For any live shift $d$ consider

$$
A_s(x;d)=D_s(d)-D_{(x-1)^2}(d).
$$

The [two area measurements](BMShift.lean) cancel the multiplier sum. For every reference on the axis they give

$$
A_s(x;d)+(3+s)=T(x),\qquad T(x)=3+(x-1)^2.
$$

Take the points $(x,U)$ and $(y,V)$ on a line through $W$ of slope $m$, with $r=x+2$ and $t=y+2$. The [partner proof](../bsd-sources/BGPair.lean) gives distinct nonzero distances and $rt=12$. The [cubic reading](BMSlope.lean) gives $T(x)=rm^2$ and $T(y)=tm^2$.

Ask whether there is any $v$ with $A_s(x;d)=rv$ and $A_s(y;g)=tv$. Even $d$ and $g$ may be chosen independently. If the two conditions hold then

$$
r(m^2-v)=3+s=t(m^2-v).
$$

[Cancellation](BMCancel.lean) forces $v=m^2$ and $3+s=0$. Conversely these values work on every such chord. Lean uses products and agreement of rows throughout. [bm_fit](BMFit.lean) proves the exact equivalence before using a theorem about order or rank.

At this reference the change is the original prime trace. Selecting points where it is a rational square gives the [one independent answer](../bsd-sources/BGRule.lean) for the restricted line rule at every live shift. A reading with a negative answer is forced to be the tangent test. This is a consequence of exchange. The yes/no pattern at the two original points alone would not determine $s$. For example, $s=-8$ gives changes $8,9$ with the same square pattern as $3,4$ but different ratios.

## Scope

The division by anchor distance tests the factor already measured in $Y^2=(x+2)T(x)$. Its choice is explicit. A comparison of the raw changes on $E,G$ always differs by one. The theorem does not select every possible normalization. It proves uniqueness under the exchange for this measured factor.

Here $s$ is a squared displacement, distinct from the analytic argument of an L-function. The free rank of the rational points and the central order of their global L-function have not been identified in Lean. The [identification notes](../bsd/IDENTIFICATION.md) explain the separation and the remaining question from the [paper](https://zenodo.org/records/20807682).

## Verification

[check_match.py](check_match.py) checks inherited declarations against the [source ledger](../verification/bsd-sources/summary.json) and uses the [shared checker](../bsd-points/check_points.py) for the input and foundation locks. [bm_model](BMModel.lean) applies the same theorem to the inherited closed witness. The [tests](test_match.py) include independent exact calculations of the ratios using the two shifted columns. They reconstruct the reference from the mismatches at zero and one on all 48 nonanchor sample points and 16 ordered pairs of shifts.

~~~sh
python3 -B bsd-match/check_match.py --replay
python3 -B bsd-match/check_match.py --inventory
python3 -B bsd-match/test_match.py
~~~

The [fresh replay](../verification/bsd-match/replay.txt#L2364) compiled 478 source modules, including nine here. All 14 new theorems and four definitions reported no axioms. The guard discarded the first output of RHWeakAction after object creation. The retry passed. The three binder domains matched the original input, and a corrupted public proof was rejected. The independent kernel checked 4,492 declarations including 3,632 theorems without Lean natural numbers or the field model. The [inventory](../verification/bsd-match/summary.json) retains the same 82 host declarations and 14 project primitives. With the closed example the [kernel record](../verification/bsd-match/kernel.json.gz) contains 7,744 declarations and 6,073 theorem statements. The inventory comparison and all 13 tests passed, following 17 [source tests](../bsd-sources/test_sources.py) and the 259 earlier regression tests.
