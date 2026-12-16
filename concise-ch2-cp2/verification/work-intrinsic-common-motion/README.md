# A shared comparison and a moving input

[Common.select](CommonSelection.lean#L51) constructs the two signed geometries on the **original point type**. It derives the compact cubic, exact recovery of the table, arithmetic, point logic, quadrance and spread from [one simultaneous test](proofs/Datum.lean#L464). The proof contains no classification of candidate geometries.

For any ternary table \(K\), [Common.original](CommonCriterion.lean#L100) proves

\[
  (\exists e,f,o\;\mathrm{DatumTest}(K,e,f,o))
  \quad\longleftrightarrow\quad
  \mathrm{ClosedTable}(K)\land\mathrm{WholeComparison}(K).
\]

Here [ClosedTable](../work-native-intrinsic-limits/NativeFlowDual.lean#L23) includes a nonempty table, a unique constant-row value, the geometric conditions for reconstruction and agreement at every triple after recomputation. [WholeComparison](../work-native-total-comparison/NativeTotalCompare.lean#L46) tests all the full replies admitted by the joint reading. Existence of an example satisfying both is open.

## Reading the test

Write \(K(x,a,b)\) for a comparison with inputs \(x,a\) and output \(b\). For each admissible [script](proofs/Datum.lean#L423) \(U\) let \(S_U\) be the [response](proofs/Datum.lean#L391) obtained by comparing persistent images of the two inputs. Scripts are graphs of values of printed expressions with a phase condition and a bound on the rate of approach. The [shared table](CommonInput.lean#L50) consists of exactly the triples belonging to every response

\[
  C(x,a,b)\ \longleftrightarrow\ \forall U,\quad
       \mathrm{Script}(U)\ \Rightarrow\ S_U(x,a,b).
\]

The test requires the following conditions on the same table and marks.

| Condition | Requirement |
| --- | --- |
| [Reporting](CommonShow.lean#L49) | Each point can be taken by a label-preserving symmetry to an endpoint identified by a report, or to the origin. An aligned point must be reported in place. A report uses one stream of actual points. |
| [Local edges](proofs/Datum.lean#L435) | Each incidence has an incident image whose two marked readings are exchanged under every linked motion. Images chosen for different incidences need not be supplied together. |
| [Orbit equation](proofs/Datum.lean#L364) | The table agrees with the joint reading after the permitted variations of the inputs. The reading uses the two marked directions, shifts, projections and a stopping rule. |
| [Moving input](CommonInput.lean#L55) | A permutation \(J\) of the points fixes \(f\), preserves \(K\) when applied to all three entries, and moves the first input of one shared comparison. |

The last line requires \(C(x,a,b)\) and \(Jx\ne x\) for some \(x,a,b\). Neither the point nor its output is prescribed. No permutation has to be supplied for each script. There is still a universal quantifier over scripts in the definition of \(C\).

The [input inventory](Inputs.md) gives all the underlying dependencies. Among these are projective operations defined by incidence and tests on streams. The theorem does not yet explain why bare symmetry of a relation would produce these four conditions.

## From one moving input to the full geometry

1. [Local recovery](CommonLocal.lean#L138) determines the origin and recovers a global exchange of marks by proving agreement of the local choices on incidence rows. The reports at this stage carry no partner stream or rule for moving a stream under arbitrary symmetries.
2. Suppose a whole-table action fixes the second mark and a phase. It carries a [persistent endpoint](CommonImages.lean#L52) into the same report. On the marked axis, [the only possibilities](CommonFixed.lean#L52) are to fix a point or take it to its incident neighbour. Applying the same reasoning to the doubled point [rules out the second possibility](CommonRigid.lean#L100).
3. The two recovered coordinates then give [two possible actions](CommonMirror.lean#L54) on the whole space. One keeps every row unchanged. The other acts by the adjoint on both coordinates. A genuinely moved point rules out the first action, even without assuming stable point equality. The permutation therefore supplies [a partner for every emitted point](CommonInput.lean#L70).
4. The origin is fixed, so the moving input is nonzero. Its shared comparison gives [an intersection for every script](CommonMirror.lean#L70). These intersections and the recovered partners give [the full basis on the original points](CommonCriterion.lean#L105). The [converse](CommonMirror.lean#L85) constructs a suitable permutation from the recovered mirror.
5. Both signs have the same incidence and give closed tables. The compact sign alone satisfies whole comparison. The other sign has a pole. The crossing constructions agree with addition, multiplication, quadrance and spread. Any two passing tables admit a correspondence preserving both inputs and the output. [Iteration](CommonShared.lean#L98) reproduces the same conditions and verifies the rule allowing the next return.

The [exact comparison with the earlier test](CommonCriterion.lean#L76) isolates the extra content of working on the original points. The new test is equivalent to the earlier relational result together with a bijective choice of partners fixing \(f\). The earlier test alone gives full closure on flags. The new input supplies a point permutation. The proof derives what that permutation must do.

## How much the symmetries determine

[Common.relational](CommonShared.lean#L52) gives a separate result for the earlier reporting condition. One detectable action of the shared table \(C\) suffices in place of a separate action for every response. It uses a relation acting on all three entries and a witness that changing only the first input alters one comparison. It requires no permutation on the point type.

The next results assume local return and the earlier reporting test, before assuming persistence. Let \(P_U\) say that the tests for \(U\) have a common intersection. For every triple, [Common.response](CommonRestriction.lean#L57) proves

\[
 S_U(x,y,z)\quad\longleftrightarrow\quad
 K(x,y,z)\ \land\ \big((x=o\land y=o)\ \lor\ P_U\big).
\]

The [same formula for the shared table](CommonRestriction.lean#L79) uses one proposition \(P\) meaning that every script has an intersection. This description works constructively, without deciding \(P\).

* For either formula, [exact agreement](CommonRestriction.lean#L102) is equivalent to the proposition in the formula.
* [Equality of the sets of symmetries](CommonSymmetry.lean#L78) is equivalent to its double negation. This statement quantifies over relations covering both sides and preserving the three entries simultaneously. For the shared table the double negation is outside the universal statement.
* For **arbitrary** propositions in this restriction formula, [upgrading symmetry equality to agreement in every case](CommonSymmetry.lean#L107) is equivalent to [bit coverage](../work-native-intrinsic-bits/NativeIntrinsicBitsLogic.lean#L28), hence excluded middle. This leaves open the logical strength needed for the particular propositions arising from scripts.

[Every finite cutoff](CommonCentre.lean#L126) returns the original table. Even the limiting response [retains the origin entry](CommonCentre.lean#L116). [Euclid.failed_common](CommonEntry.lean#L28) exhibits a countable cubic example passing the three preliminary tests. Across all scripts the only shared entry is \((o,o,e)\). This table has a new symmetry and its sole first input is fixed by every permutation of the original table that preserves all comparisons. Nonemptiness and success at every finite cutoff therefore leave a real gap.

## Remaining foundations

[Existence](CommonSelection.lean#L94) is still conditional. [Every instance implies WLPO](CommonSelection.lean#L99), which says of each Boolean stream that either all entries are false or it is impossible that all entries are false. The proof constructs the intrinsic signed geometries. Their identification with the standard analytic CH² and CP² remains open. A correspondence between passing tables need not supply a chosen bijection between arbitrary carriers.

## Proof audit

The [declaration guide](Declarations.md) covers 62 named theorems and six written definitions in 17 modules. Lean also generated one auxiliary definition for pattern matching. The [complete dependency inventory](probes/declarations.jsonl) gives types, owners and dependencies for 13,196 declarations. [Machine-readable results](foundation-progress.json) separate the direct selection proof, the criterion, the example and the combined proof.

* The [independent statement](proofs/Datum.lean#L471) uses only the implicit Init import. [The checker](proofs/Check.lean#L68) compares the exact formula and all 116 project declarations among 130 dependencies with the exported proof data. The input side reaches 99 project declarations. The paired stream, the mirror function satisfying the twin law, and the original frame motion occur as derived content. The earlier Movable and VisibleMotion predicates do not occur in the direct proof.
* The [direct proof](proofs/Direct.log) includes 8,391 proofs. No table evaluator, field model, Mathlib declaration, or declaration from any of the [37 classification modules](forbidden.txt) enters this proof. Those 37 modules are on the inherited source import path. [Source checks](probes/Scope.log) also show historical results on that path which use Lean's three standard axioms. Both standalone proofs replay in an empty environment with zero imports, zero axioms and trust level zero.
* The [combined replay](proofs/Common.log) checks the counterexample too. The kernel checks recordings for each of the 9,604 underlying theorems in the constructed table and again for every full realization. The recording rules take an existing proof. A recorded implication retains its premises, so these checks give no unconditional witness.
* Two clean builds produced byte-identical proof exports and audit reports. [Negative tests](proofs/negative.py) change the moving-input requirement, the shared comparison, and the in-place reporting clause individually. The checker must reject each at the changed definition.

### Rechecking

Run these commands from this directory.

```sh
python3 -B check_entrypoint.py
python3 -B proofs/recheck.py
python3 -B proofs/negative.py
python3 -B probes/query.py Common.select --to Common.fixed_or_edge
python3 -B probes/query.py Common.criterion --to Common.moving_back
python3 -B probes/query.py Common.logic_boundary --to Common.bad_swap
python3 -B check_entrypoint.py --rebuild
```

The first command checks the recorded builds and inherited inputs. The two commands under `proofs/` work with just that directory and the pinned Lean 4.29.1 toolchain. If the same toolchain is installed elsewhere, set `COMMON_LEAN_ROOT` to its root. The last command repeats compilation and replay. Build outputs stay in this separate development.
