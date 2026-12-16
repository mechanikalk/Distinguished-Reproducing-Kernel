# What simultaneous consistency forces

The [previous calculation](../work-native-incidence-calculus/README.md) classified seven fixed assignments of 30 propositions. This proof takes the 40 rules directly and derives the unique consistent assignment without first listing the seven possibilities. Lean reports **no axioms** for the [finite selection theorem](NativeConstructiveSelection.lean), its [three independence controls](NativeIndependentChecks.lean) and the [abstract dimension theorem](NativeFiveReadings.lean).

The [geometric result](NativeReadingsMinimal.lean) goes further. Once a Boolean report satisfies the simultaneous fixed equation, checking seven of its entries against one chart suffices to check all 30. Every one of the seven is necessary within this set. The geometric results still depend on three Lean axioms.

## The finite proof

Let b assign a Boolean value at every natural address. A rule fires when all of its premises are true in b. A fixed report has a true bit exactly at each address reached by a firing rule. There are no initial facts. The [direct update](NativeDirectUpdate.lean) uses the original table. The earlier generic update also tested membership in the empty list of initial facts. This test reduces to false, so the old and new values agree by `rfl` at every address.

Take a natural number m, a predicate L on any type with an element t, and the following five agreements. Each row specifies what a true bit means. A false bit denies the same proposition.

| Address | Proposition |
| ---: | --- |
| 11 | m ≠ 0 |
| 12 | m ≠ 1 |
| 15 | m ≤ 2 |
| 25 | L holds at every argument |
| 3 | L holds at t |

[The meanings alone](NativeElementaryConsistency.lean) force three constraints. At least one of 11 and 12 must hold. At least one of 12 and 15 must hold. Address 25 implies address 3. These constraints are proved from the five agreements.

[The fixed equation](NativeConstructiveSelection.lean) lets us reason backwards. If 12 or 15 is true, every possible rule producing it requires trace balance. A true 11 or 12 requires a unit test. In conjunction these force unit length of the moved anchor and zero coupling. The forward rules now give incidence along the entire line. Specializing at t forces the mark. The rules capable of producing the mark force matching, then repetition. The first 27 implications now yield every bit through address 29. Every later address is false because no rule targets it.

[Classification](NativeFiveReadings.lean) proves an equivalence for arbitrary b, m, L and t.

* The report is fixed and agrees with those five meanings.
* The report is true precisely at addresses 0 through 29, m equals two and L holds everywhere.

The proof compares functions at each address. It uses Lean induction, equality, natural numbers, lists, Booleans and the given table. In particular the dimension predicates include the comparison with two. This theorem concerns the joint constraints of this specified system. It does not derive the choice of the predicates or the table from an empty language.

## Agreement with the compact chart

For the geometric line take L(s) to mean compact orthogonality of G²u + sGu to u, and t = 1. The first five readings determine dimension two. They still admit nonunit anchors. To recover the other interpreted claims, take a binary relation P, write R(x,y) = P(Gx,Gy), and read two further addresses.

| Address | Proposition |
| ---: | --- |
| 0 | R(x,y) agrees with compact orthogonality for every x,y |
| 2 | R(Gx,Gy) agrees with R(x,y) for every x,y |

[The bridge](NativeConstructiveBridge.lean) proves that agreement on these seven entries is equivalent to agreement at every address on fixed reports. The proof also gives the complex dimension two survivor in the specified four-family comparison using the five readings and the earlier stored numerical exclusions. [The signed equations](NativeSevenReadings.lean) now use seven readings. They have the same unique solution family on each given register domain. Every prepared step retains the previous checked archive and produces the report on the solution's own compact zero relation.

## Seven deletion tests

The codes below are the bits for matching, unit length of Gu and zero pair trace, in that order. The [claim inventory](../work-native-incidence-calculus/claims.json) lists the corresponding fixed assignments.

| Omitted address | Code | Chart dimension | Witness |
| ---: | --- | ---: | --- |
| 11 | 101 | 1 | Complex twist |
| 12 | 101 | 0 | Empty compact incidence |
| 15 | 110 | 1 | Complex twist |
| 25 | 011 | 2 | Transverse coordinate 2 |
| 3 | 011 | 2 | Transverse coordinate 1 |
| 0 | 111 | 2 | Empty entering relation |
| 2 | 111 | 2 | Rescaled entering relation with nonunit anchor |

For example, 011 reports a whole incident line and denies incidence at slope one. With transverse coordinate 2, every slope misses, so address 25 is wrong. With transverse coordinate 1, every slope hits, so address 3 is wrong. [The two witnesses](NativeLineOmissions.lean) use the same entering relation. The [dimension examples](NativeDimensionOmissions.lean) preserve both matching and repetition.

[Minimality](NativeReadingsMinimal.lean) quantifies over every subset of these seven addresses. Each proper subset admits a fixed report that agrees on that subset and disagrees elsewhere. Another set of addresses could give a smaller test.

## Verification and remaining assumptions

From the independent concise root run the following commands.

```sh
python3 -B verification/work-native-constructive-selection/check_entrypoint.py
python3 -B verification/work-native-constructive-selection/check_entrypoint.py --rebuild
python3 -B verification/work-native-constructive-selection/check_readings.py
```

The [collector](ConstructiveAxioms.lean) rejects new axioms and admitted proofs. Its [inventory](core-owners.json) includes 126 declarations and 103 theorem entries across ten new modules, counting generated auxiliaries. Of these declarations, 47 have no axiom dependencies. The collector checks the finite modules for empty axiom lists, except the explicit specialization to the constructed geometric carrier. Four transitive dependency checks exclude 23 named earlier results or definitions, including the earlier enumeration and selection theorems. The signed history separately reuses the previous solution.

The old generic update carries `propext` and `Quot.sound` in its definition, so even the direct comparison by `rfl` reports those dependencies. The chart interpretation, geometric minimality and signed family also use `Classical.choice`. There are no Mathlib or Drk imports in this native closure. The constructed scalar model, generator, incidence formula, choice of comparison families, rule meanings, profiles and preparation of the archive remain part of the setting. The [foundation inventory](foundation-progress.json) records that boundary.

The rebuild uses an empty local artifact directory and pinned earlier dependencies. The [independent reviews](reviews) cover all ten new mathematical modules. The separate finite check compares 84 cases and all seven omission patterns against the earlier inventory. Lean proves the general statements and constructs the chart witnesses.
