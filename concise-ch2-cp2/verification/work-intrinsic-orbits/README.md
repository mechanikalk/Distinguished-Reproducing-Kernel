# Which symmetries and which comparisons are possible?

[The selection theorem](OrbitSelection.lean#L73) starts with an arbitrary table F on a type X and three marks e, f, o. Write K(x,y,z) for F(x,y) = z and P for Links K. There is no quantified class of candidate geometries. Under the [joint test](OrbitImage.lean#L61), a total comparison exists between any two passing tables. All such comparisons give **the same one-to-one matching on the fixed scalars**, even when the tables have different point carriers. The possible differences between comparisons on the remaining rows are classified below.

This is a conditional uniqueness result. Existence of a passing table, construction of the tests from the primitive datum, and identification with the analytic CH²/CP² pair remain open.

## What the table must reproduce

[Local return](../work-intrinsic-reflection/ReflectCell.lean#L85) still asks for a probe frame, orbit separation, a path equation and a calibrated joint observation. Its probe frame uses paired motions M and N. Each covers the points in both directions and respects line alignment. Moving the first argument by M and the second by N preserves the original comparison value in both orders. Such pairs are tested directly on F.

[The second condition](OrbitImage.lean#L55) applies the same rule to the actual origin row and to every [generated readout](../work-intrinsic-rank/RankInput.lean#L43). The origin row is the graph of j ↦ F(o,j), which local return proves is constantly e. A readout consists of printed samples seeded by a reversed pair returning o, a speed bound, and a process generating points with their projective conjugates.

1. Fix an input U and a paired motion M,N. A point y is an [image](OrbitImage.lean#L44) when at every mark j some x related by M to y fits the sample at that mark. A fit uses two successive incidence balls. The preimages may initially vary with the mark. The rule asks for at least one image.
2. One [report](OrbitImage.lean#L47) must account for **all** those images. It is a generated readout V. Each image y must admit an identity image z of V such that y=z or F(y,z)=o. The same V works for every y in this test. The report can change when U or the motion changes.

The activation requirement in step 1 contains a real completeness condition. For the identity motion on a generated readout, it asks for a simultaneous fit at every mark. [Consistency](OrbitPin.lean) shows that a single preimage suffices for arbitrary paired motions as well. [Recovery](OrbitReport.lean#L108) proves equivalence to the previous two zero-entry conditions under local return. It also gives uniqueness of the image without putting uniqueness into either step.

## Two starting observations suffice for the symmetry theorem

[TwoRows](OrbitPin.lean#L88) asks for reports for the origin row and for just one generated readout meeting o, under every paired motion. It makes no demand for activation of every generated readout. [The equivalence](OrbitReport.lean#L96) proves that this restricted test already gives exactly the previous row coverage condition.

* The origin row supplies a reading at e. Paired motions take e to each nonzero point of its axis. Consequently, every such point or its incident partner appears in a report.
* Suppose the chosen readout at o also meets a nonzero x. A paired motion can take x to e while fixing o. The same report would have to meet o, and also e or its incident partner. [The distance estimate](OrbitApart.lean#L57) makes this impossible. This gives uniqueness for the chosen readout and hence [separation](OrbitPin.lean#L100) for all readouts.
* [The equivalent invariance conditions](OrbitCoverage.lean) identify the remaining content as the existence of a phase, preservation of the germ at the origin, and preservation of visibility under the paired motions. These feed the earlier [four-coordinate and arithmetic theorem](../work-intrinsic-symmetries/SymIntrinsic.lean#L55).

## What the symmetry can change

A graph symmetry pairs points in both directions and preserves and reflects the entire three-place graph, including its output. This differs from a paired motion acting on the two arguments with the output held fixed.

* With [local return alone](OrbitRotation.lean#L112), symmetries that also preserve the comparison values literally are exactly the covering subrelations of rotations (a,d) ↦ (a,d·b) where b·b† = e.
* With [the two reports](OrbitSelection.lean#L43), every graph symmetry has [one of two actions](OrbitAction.lean#L43). It either rotates, or conjugates both coordinates before rotating. Every unit factor and both choices occur. The image of f determines b. An asymmetric comparison distinguishes the two choices. Both parameters are unique.
* In [composition](OrbitCompose.lean#L73), applying (b,i) followed by (c,j) gives ((if j then b† else b)·c, i xor j). [The inverse laws](OrbitInverse.lean) use equality of incidence rows as the identity. The inverse rotation has factor b†. A reversing action squares to the identity, and every rotation is a product of two reversing actions. Different representatives of a row can still occur.

Under the full test, a [comparison](OrbitBetween.lean#L44) may relate two different types of points. [Any two comparisons](OrbitUnique.lean#L103) differ on rows by a unique action of the target. Conversely, following a comparison by any such action gives another comparison. On a [fixed scalar](OrbitUnique.lean#L76) every comparison pairs it with precisely the same target scalar, which pairs back with that scalar alone. This gives a canonical relation in both directions without choosing a function on carriers.

## What remains to prove

After local return there are two tasks. Supply [the two reports](OrbitPin.lean#L88), and show that every generated readout admits an image under the identity. Together they suffice by [recovery](OrbitReport.lean#L108) and the preceding [survival theorem](../work-intrinsic-symmetries/SymInput.lean). It remains open whether the reports alone suffice for this last step.

[Two actual tables](OrbitWitness.lean#L61) demonstrate the difficulty. The twisted quadratic extension has local return and asymmetric comparisons, yet has no readouts. The untwisted model has the phases and preserves the germ at the origin. For one readout **every paired motion admits images at every finite cutoff, but no motion admits a single image valid at all marks**. Both tables fail the two-report test, so these examples leave the implication from that test to completeness open.

[Row coverage](OrbitLogic.lean#L140) proves that every square value is fixed and that it is impossible to lack a positive rational bound. A proof producing such bounds for all square values is equivalent to [separating every distinct radial pair by disjoint balls](OrbitBounds.lean#L150) of some positive rational squared radius. With the full test, that separation would imply [LPO](OrbitEntry.lean#L44), the principle that a Boolean sequence is all false or has a true entry. The full test itself gives [WLPO](OrbitEntry.lean#L54), which only decides whether all entries are false. The [auxiliary reverse implication](OrbitBounds.lean#L135) from LPO to bounds takes binary countable choice explicitly. Neither choice nor LPO is a premise of the selection theorem.

[Iteration](OrbitEntry.lean#L58) recovers the same motion condition on subsequent tables and records that equivalence. [Existence](OrbitEntry.lean#L73) is equivalent to existence of a closed whole function table. Neither side has been proved unconditionally.

## Checking the result

The [input inventory](Inputs.md) traces 117 declarations, including 14 from core logic and 11 generated project constructors and recursors. This counts dependencies of the formula. The two conjuncts share 24 declarations. Four local definitions occur in the test. The other four describe intermediate conditions or conclusions.

The [theorem inventory](theorems.json) and [audit](orbit-audit.json) cover 88 theorems, eight definitions and one compiler-generated pattern matcher in 17 mathematical modules. No mathematical declaration was excluded. [OrbitReplay](OrbitReplay.lean) submits the following four dependency sets to separate initially empty Lean 4.29.1 kernel environments at trust level zero.

| Replay | Submitted declarations | Theorems | Generated recursors |
| --- | ---: | ---: | ---: |
| Direct selection | 11,722 | 8,574 | 235 |
| Recovery | 3,309 | 2,467 | 59 |
| Two examples | 12,273 | 8,910 | 242 |
| Combined | 12,780 | 9,333 | 244 |

Ordinary compilation transitively loads [37 historical family-search modules](forbidden.txt). All four sets exclude every declaration from these modules. No Mathlib or Drk module is loaded. The direct and recovery proofs also exclude the concrete field models. All local theorems have empty axiom lists. The [historical controls](probes/Scope.log) still report propext, Classical.choice and Quot.sound.

The combined replay also checks membership of each of the 9,333 theorems, including the recording rules themselves, in two scopes. One is the fixed incomplete table. The other is conditional on a whole realization. Membership preserves the hypotheses of the recorded statements. This leaves the premises of the selection theorem in force.

The [standalone checker](proofs/Check.lean) compares the 103 project declarations used in the criterion with [Datum.lean](proofs/Datum.lean), which imports only Init. The checker uses Lean's metaprogramming API. The proof payloads use no imports, axioms or quotient primitives. The [direct replay](proofs/Direct.log) checked 11,957 declarations. The [combined replay](proofs/Orbit.log) checked 31,690 declarations including 27,999 proofs after recording. These results rely on Lean's type theory and kernel.

With the pinned Lean compiler, the proofs directory can be verified independently of the project. Set `ORBIT_LEAN_ROOT` if the compiler lives elsewhere.

```sh
python3 -B proofs/recheck.py
python3 -B check_entrypoint.py
python3 -B probes/query.py OrbitTest.select_orbits --to OrbitTest.canonical_fixed
python3 -B probes/query.py OrbitTest.recover --to OrbitTest.origin_apart
python3 -B probes/query.py OrbitTest.disjoint_lpo --to OrbitTest.stopped_witness
```

The second command also verifies the [preceding symmetry checkpoint](../work-intrinsic-symmetries/README.md), both clean build receipts, the theorem inventory, and the input and proof dependency graphs. Add `--rebuild` to repeat the local build and standalone replay.
