# Which comparisons do the rational lines force?

[BJResult](BJReturn.lean) tests two proposed identifications on the [same four classes](../bsd-four/README.md). First give a rational point an arbitrary yes-or-no answer. Which answers respect the measured lines? Then return to the columns of the prime graph. How much of the resulting comparison is already visible in their shifted areas?

The member is $Y^2=x^3+8$. The labels below are coordinates of recovered rows. The three points $W=(-2,0)$, $E=(1,3)$ and $G=(2,4)$ are on the same measured line $Y=x+2$. The origin in the row arithmetic is the scalar zero. It is separate from the anchor $W$.

## One question about a line

Take two rational points $(x,U)$ and $(y,V)$. A chord of slope $m$ gives a third abscissa $z$ with $x+y+z=m^2$. For repeated abscissas the [first change](../bsd-points/BPContact.lean) must give contact at the first point. [BJThird](BJRule.lean) uses just these comparisons. Neither rationality of the slope nor information about the signs of the split is supplied.

[BJRule](BJRule.lean) asks for every rational point $(z,Z)$ over that abscissa

$$
J(z,Z) \quad\longleftrightarrow\quad (J(x,U)\longleftrightarrow J(y,V)).
$$

Using either ordinate over the output is part of the question. This models a binary reading of an abscissa. The assertion that an arbitrary point is such an output requires proof. The predicate $J$ itself takes both coordinates. Its answer need not be assumed decidable, constant on verticals, or insensitive to changes of row representatives.

* [bj_reach](BJVertical.lean) puts every rational point on the output side of a line. Away from the anchor, read the chord through $W$ backwards. The other distance from $W$ is live because the distances multiply to twelve. At the anchor use $E,G$ as inputs. Consequently the rule forces vertical agreement, including at different representatives of the same row.
* At a repeated input the two answers agree. [bj_neutral](BJRule.lean) therefore forces a positive answer at every tangent residual. [bj_equal](BJRule.lean) proves that [incidence agreement](../bsd-split/BSRelation.lean) implies agreement for every such $J$.
* Conversely, the prime-trace square test $S$ and the incidence test $B$ from [BFTable](../bsd-four/BFTable.lean) both satisfy the line rule. On each measured triple, [BSLine](../bsd-split/BSClasses.lean) and [BFExact](../bsd-four/BFExact.lean) say that two points agree on both tests precisely when the third answers yes to both. This holds in all three orders. The two answers can be decided by the four-class proof. For either test, two positive answers force the third. Three negative answers would force three distinct values of the other binary test. This gives the [separate composition laws](BJCycle.lean). [bj_step](BJLaws.lean) compares the actual residual with the one supplied to the rule using uniqueness of the chord slope and the sum. It handles contact directly.
* [BJChoice](BJChoice.lean) supplies readings for every decided pair of answers at $E,G$. [BJControl](BJControl.lean) shows that agreement on these two points forces agreement at every rational point. Here and throughout, equivalence of answers suffices. No equality of predicates is presumed.

| Reading | $E$ | $G$ | $W$ | Tangent residual |
|---|---|---|---|---|
| Always yes | Yes | Yes | Yes | Yes |
| $B$ | No | No | Yes | Yes |
| $S$ | No | Yes | No | Yes |
| $S\leftrightarrow B$ | Yes | No | No | Yes |

The anchor is accepted precisely when the two live answers agree. In that case [bj_control](BJControl.lean) gives, on every rational point $P$,

$$
J(P) \longleftrightarrow B(P)\lor J(E).
$$

Thus **one negative answer anywhere forces the entire reading to be $B$**. Its existence is witnessed by the actual incidence test, which accepts $W$ and rejects $E$. Acceptance of $W$ is a meaningful restriction. The other two nonconstant readings distinguish it from a tangent residual.

[BJAll and BJAtAnchor](BJVisible.lean) ask if two points agree for every line reading, or just for those accepting the anchor. These tests quantify over predicates without mentioning the four classes. The first recovers exactly the comparison at either of the two signed states. The second recovers agreement of the single answer $B$.

## What do the same two columns measure?

The [paper](https://zenodo.org/records/20807682) suggests looking for a common local observation, including the effect of exchanging a pair. Start with [BIShift](../bsd-identity/BIEuler.lean). Subtract the same row $r$ from each diagonal entry and measure the area. [BJScale](BJScale.lean) asks for $d$ such that this area is $rd$. Dividing by the shift is a comparison chosen for investigation. The following properties of it are forced.

Write $n$ for the original area and $c_z$ for the trace at squared displacement $z$. The [shift identity](../bsd-identity/BIEuler.lean) gives $rd+rc_z=n+r^2$. Thus for $r+u=c_z+d$ the exact test is $ru=n$. [bj_factor](BJScale.lean) proves both directions. A live shift always has a reading. For any two shifts giving this same reading at the same $z$, the two pairs have equal sum and product. The [two-row comparison](../bsd-points/BPRoot.lean) fixes the pair up to interchange.

[BJMirror](BJMirror.lean) consequently gives
$$
d_z(r)=d_z(v) \quad\longleftrightarrow\quad r=v\ \lor\ rv=n.
$$

For the selected $n=2$, the unit and the norm do give a common reading at every $z$. If $rv=n^2$, the two readings agree only for identical shifts.

Now hold $r$ fixed and change the displacement. At the actual split $s=-3$ the trace is zero. At $z=(x-1)^2$ the same $r$ has the same partner $u$. Subtraction eliminates their common sum. [bj_change](BJChange.lean) proves an identification valid at **every live shift and every aligned abscissa**,

$$
d_s(r)-d_z(r)=3+z=T(x).
$$

The left side uses shifted areas alone. The right side is the original probe reading. [BJVisible](BJVisible.lean) applies the rational square test to the left side. For each realized order and both actual signed states it gives the line reading $S$. In particular this test rejects $W$, since $T(-2)=12$. Varying the shift in this comparison cannot turn it into $B$. Combining it with $B$ suffices to detect everything seen by the line rule.

## Scope of the identification

There is a specific arithmetic issue in the [local conjugation argument](../../papers/bsd-compact-dual/tex/main.tex#L177). For $\alpha_p\beta_p=p$, the displayed quotient $p^{1-s}/(\alpha_p p^{-s})$ is $\beta_p$. The local factor term $\beta_p p^{-s}$ requires $p^{1-2s}$ in the numerator. Swapping the two roots preserves their product and can be done at fixed argument. If the multiplier is written $r=p^s$, reflection to $2-s$ would pair it with $p^{2-s}$, hence product $p^2$. The measured normalized area imposes product $n$ for distinct partners. The calculation with exponents is a reading of the paper. The Lean theorem tests the two products directly on the columns, without identifying those columns with Frobenius or assuming good reduction. A global functional equation may use more information than any individual local factor.

The internal result establishes one independent binary answer after accepting the anchor and explains exactly which other answer the normalized area supplies. Free rank still requires a comparison with all rational point directions. The [incidence generation question](GENERATION.md) gives a concrete way of testing that implication on this member. A central order requires a transfer preserving multiplicity in the analytic variable for the same curve. The simple zero of the trace in squared displacement and the double zero of the two-traversal area still coexist. The result does not establish classical BSD on this member or on arbitrary elliptic curves.

## Audit

[bj_return](BJReturn.lean) starts at the locked [polar_select](../polarization/RHPolarSelection.lean#L46) input. It obtains the marked solution at each allowed unit, derives the comparisons, then records them. [bj_result](BJReturn.lean) takes the existing points and graph from [bf_result](../bsd-four/BFReturn.lean). The new comparison uses those same two signed witnesses for each realized order. [bj_model](BJModel.lean) instantiates the result using the inherited closed model.

[check_lines.py](check_lines.py) pins the four-class ledger, checks the source closure and inherited declarations, and uses the [shared checker](../bsd-points/check_points.py) to enforce the binder, import and host-dependency locks. It checks that the line rule, area measurement, prime reading and incidence test are defined independently of the claimed identifications. The [inherited host rules](../bsd/README.md#audit) include types, predicates, quantification, logical connectives and their eliminators, equality, reduction and kernel checking. The closed example still uses a tower indexed by Lean natural numbers. No independent replacement of the host logic is claimed.

Run from the separate copy with the prepared compiler and base archive.

~~~sh
python3 -B bsd-lines/check_lines.py --build
python3 -B bsd-lines/check_lines.py --replay
python3 -B bsd-lines/check_lines.py --inventory
python3 -B bsd-lines/test_lines.py
~~~

The [fresh replay](../verification/bsd-lines/replay.txt#L2272) compiled 449 source modules, including 13 new ones. Each of the 26 new theorems and 17 definitions reported no axioms. The guard discarded the first outputs of HMSignal, HNCopy and BSReading when it lost a memory reading after object creation. The reported peak was 851.1 MiB. Each guarded retry succeeded before replay. All three input domains matched the locked reference. The public proof replayed 4,421 declarations including 3,581 theorems without the field model or Lean natural numbers. The [inventory](../verification/bsd-lines/summary.json) retains the original 82 host declarations and 14 project primitives. With the model the [kernel record](../verification/bsd-lines/kernel.json.gz) has 7,673 declarations and 6,022 theorem statements. A deliberately corrupted public proof was rejected.

The inventory comparison and all 22 [tests](test_lines.py) passed. These include mutations of the input, missing comparisons, cross-dependencies and supplier changes. The independent coordinate checks use exact rational arithmetic on 49 points, both choices of ordinate on outputs, all 16 ordered pairs of patterns and all 16 predicates on those patterns. Two checks concern only the proposed descent in [GENERATION.md](GENERATION.md). The shared datum lock, thermodynamics inventory and six earlier BSD inventories were checked again. All 237 earlier regression tests passed. The [earlier thermodynamics replay](../bsd/README.md#audit) remains the fresh comparison for those unchanged sources.
