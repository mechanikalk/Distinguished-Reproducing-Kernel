# The tangent forces a strict drop

The original [BUFree](../bsd-general/BUSpan.lean#L41) asks for *some* strict witness at each new position. [BYsCore](BYsDirect.lean#L51) proves that the tangent itself supplies this witness. The proof applies to every nonsingular short integral equation and any closed family. The full [BUBSD](../bsd-general/BUClaim.lean#L26) equality remains open.

## The restriction on a single position

Write $C[x]$ for [BUSpan](../bsd-general/BUSpan.lean#L19), the positions forced by closure from $C$ and $x$. If $r$ is live, the following are equivalent.

* $r$ is free over $C$.
* $r$ is outside $C$ and, for **every** $x$ in $C[r]$ outside $C$, a line through $x,x$ gives a third position $t$ outside $C$ with $x$ absent from $C[t]$.

In the forward direction every such $x$ has a genuine tangent. Every output distinct from $x$ on the repeated input agrees with the tangent up to row equality. For that output [bys_drop](BYsDrop.lean#L50) gives

$$C \subsetneq C[t] \subsetneq C[x].$$

The first strictness is witnessed by $t$, the second by $x$. The reverse implication uses only closure under the given line. The quantifier over **every** new $x$ is retained. The [original line predicate](../bsd-general/BULine.lean) permits an all-equal triple which adds no position. Such a triple cannot witness a strict drop.

[BYsCut](BYsSplit.lean#L23) goes further. A position in $C[x]$ satisfies exactly one of two tests.

1. It belongs to $C[t]$.
2. It agrees with $x$ or lies on a line with $x$ whose third position belongs to $C[t]$.

Each line through $x$ switches the two parts, apart from the all-equal case. These parts are specified entirely by the recovered rows and lines. No parity assignment, lattice, basis, group operation on points or rank identification is supplied as input.

## Why the drop is forced

1. [bys_action](BYsAction.lean#L43) proves that acting on a row-stable live family by the old inputs and $r$ suffices. The inputs preserving the family are themselves closed by [byr_shift](../bsd-chord-return/BYrShift.lean). This also handles coincident positions.
2. [BYsNear](BYsNear.lean) collects a position and its translates by old inputs. A family is [small](BYsSmall.lean) if it contains no entire free span over $C$. Starting at $C$, adjoining one translate class preserves smallness. If a covered free span reaches the class, it recovers the centre. The original strict witness there has a span missing that whole class, contradicting earlier smallness.
3. [bys_start](BYsStart.lean) uses the actual tangent contact equation. If the tangent were already covered by $C$ and the translates of $r$, the [initial union](BYsBase.lean) would cover the free span. Thereafter, fixing one ordinate leaves [two possible outputs](BYsStep.lean) from the two signs over $r$. One is a known predecessor. If the other were covered, the same contradiction would follow.
4. [bys_extend](BYsExtend.lean#L34) extends these two alternating families. [bys_even](BYsDrop.lean#L25) uses just two extensions at a time. Membership in a part missing $r$ is preserved under two proper steps. [bys_twice](BYsAction.lean) reduces a line through the tangent to those steps or a row coincidence. The action lemma then excludes $r$ from the entire tangent span. [bys_split](BYsSplit.lean) identifies both parts using the actual span.

## The same marks and the same signed totals

Fix the old depth $s$ and its actual signed list $G$ before choosing a free position $x$. Write $H$ for the list enlarged at $x$. [bys_marks](BYsMarks.lean#L23) proves

$$G(a,c) \iff H(a,c) \land a\in C[t].$$

The tangent $t$ is itself free over $C$. [BYsTogether](BYsTogether.lean#L24) constructs its signed list $I$ at the **same** next depth. Then $H\cap I=G$ on rational pairs. The spans are strictly nested even though both lists have $3^{s+1}-1$ pairs.

[BYsCommon](BYsCommon.lean#L23) compares all three lists outside one finite set of primes, fixed before the divisor layer. If $n=3^s$, the complements $c,d,v$ for $G,H,I$ satisfy

$$c+n=d+3n=v+3n=\#E(\mathbf F_p),\qquad d=v,\qquad c-d=2n.$$

The grid count includes the extra projective position. The signed identity uses this same count at every divisor depth $j$. Writing $T_j$ for the signed total, $S_j$ for the remaining spacing sum and $J$ for the index total, the [balance](../bsd-cube/BCuBalance.lean#L42) and [increment](../bsd-chord-return/BYrIncrement.lean) give

$$T_j(p)+S_j(p)+\#E(\mathbf F_p)=J(p)+j+1.$$

Thus the exact intersection distinguishes these extensions where the remaining counts agree. This comparison stays at a single depth for the extensions. It supplies no counterexample to rank equality.

### Finite check

On $y^2=x^3-7x+10$ start at $(-3,2)$ and compare $(-2,4)$ with the tangent output $(281/64,4093/512)$. The lists each have eight marks with two common rational pairs. At 17 both complements have 12 positions. The reading changes from $-62+1012=950$ to $137+814=951$. At 37 the two lists still reduce injectively separately, yet four reduced pairs coincide across lists. This is why the exact intersection is stated for rational pairs. These finite examples test the formulas only. They do not certify freedom or fading.

## Review of the general equality

The [paper's packet-rank argument](../../papers/bsd-compact-dual/tex/main.tex#L324) requires a common realized span and control of degeneracy. Its [local comparison](../../papers/bsd-compact-dual/tex/main.tex#L584) identifies the curve at each prime. In Lean the joint restrictions must force the particular depth at which the growth test holds.

* [BYsJoint](BYsJoint.lean#L22) contains [BCuOutput](../bsd-cube/BCuOutput.lean#L20). Its grid statement and readings hold unconditionally for the supplied list. The final clause **assumes** fading at the next layer before producing a prime with the additional signed comparison.
* [BYoRun](../bsd-cell-loss/BYoRun.lean) can be supplied for a fresh point. Its next chain is conditional on freedom. The [joint test](../bsd-cell-loss/BYoJoint.lean) keeps the response and the point together, but the conditional does not yield its premise.
* [BYpJoint](../bsd-grid-response/BYpJoint.lean) reconstructs **all** independent depths from responses at **any** layer. The fixed-prime eventual test there concerns the selected layer. Reconstruction lets the prime exception depend on the stage. Eventual quiet fixes the prime first. Interchanging those quantifiers needs proof.
* [BYqJoint](../bsd-square-mass/BYqJoint.lean) assumes fading at zero to obtain its conclusion. The [exact successor reduction](../bsd-general/BUClaim.lean#L32) needs that initial estimate and both directions relating the next square test to a free extension.
* The alternating split constrains every independent direction and the comparison fixes the same total and remainder. [BOThin](../bsd-order/BOThin.lean) asks for eventual bounds on $T_j$ alone at **every sufficiently large cutoff** and for every positive multiplier. The prime identity for $T_j+S_j$ does not supply that bound. No implication from this review rests on the absence of a theorem name.

The [review](../verification/bsd-tangent-drop/review.txt) matches the 25 direct references to `BUBSD` in replayed definitions and theorem types with their sources. Each is an equivalence to another condition. There are 47 statements with matching depth names on both sides. The only literal equivalence of the original predicates at that depth is in the definition of [BUClaim](../bsd-general/BUClaim.lean#L20). This search is a check of the audited statements. It cannot exclude a proof by composing existing results.

## Checks

[Direct entry](BYsDirect.lean#L77) and [combined entry](BYsReturn.lean#L24) use the original input of [polar_select](../polarization/RHPolarSelection.lean#L46). The [closed instance](BYsModel.lean#L21) uses the existing concrete model. The checker pins the preceding sources and proof graph. It checks the original binder domains, direct proof dependencies, general closure, inherited host declarations and recursors. The finite examples and the manuscript supply no Lean proofs.

The [successful replay](../verification/bsd-tangent-drop/replay.txt) checked 3,007 modules, 13,156 declarations and 10,399 theorem statements. The combined general proof uses 9,904 declarations and 7,958 theorems without the field model or Lean natural numbers. The direct proof uses 3,414 declarations, 148 beyond `polar_select`, and has no dependency on `BUCoeff`, `BOThin` or `BOFades`. All 31 new theorems and 13 definitions have axiom reports. The full [inventory](../verification/bsd-tangent-drop/summary.json) records the source hashes. All [21 tests](../verification/bsd-tangent-drop/tests.txt) passed, including rejection of extra premises, changes to inherited declarations, missing dependencies and tests of the finite examples. The [upstream checks](../verification/bsd-tangent-drop/upstream.txt) include the datum lock, the thermal inventory and the preceding chord package. Two earlier attempts are logged separately. A guard stop at process exit and a namespace error in the dependency checker were resolved before recording the successful run.

Run from the parent directory with the shared single-process guard and 9,536 MiB limit.

~~~sh
python3 -B audit/datum_lock.py
python3 -B audit/test_datum_lock.py
python3 -B thermodynamics/check_thermal.py
python3 -B thermodynamics/test_thermal.py
python3 -B bsd-chord-return/test_chord_return.py
python3 -B bsd-tangent-drop/check_tangent_drop.py --build
python3 -B bsd-tangent-drop/replay_checked.py
python3 -B bsd-tangent-drop/check_tangent_drop.py --inventory
python3 -B bsd-tangent-drop/review_tangent_drop.py
python3 -B bsd-tangent-drop/test_tangent_drop.py -v
~~~
