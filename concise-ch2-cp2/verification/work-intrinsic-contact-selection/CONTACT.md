# Which symmetry couples the two generators?

[Symmetry test](ContactCentre.lean#L52) · [Operators](ContactOperators.lean#L45) · [Selection](ContactLeast.lean#L55) · [Models](ContactSelectionEntry.lean#L70) · [Proof statements](contact-propositions.md) · [Replay log](contact-replay.log)

## Two geometries and two readings

Let \(h(x,y)=x_1y_1^*+x_2y_2^*\) and \(H_\pm((s,x),(t,y))=st^*\pm h(x,y)\).
These formulas describe the recovered scalar codes. The [generators](OrderedBase.lean) and [adjoint tests](JointBasics.lean#L42) give the following identities on homogeneous coordinates.

| Generator | Positive form \(H_+\) | Indefinite form \(H_-\) |
|---|---|---|
| CH² boost \(B_v(s,x)=(h(x,v),sv)\) | self-adjoint | skew-adjoint |
| CP² rotation \(C_w(s,x)=(-h(x,w),sw)\) | skew-adjoint | self-adjoint |

On the common positive form, the signs distinguish the two sides. Each generator is skew-adjoint for its own geometry's form. The calculations are algebraic. Constructing analytic flows and identifying the scalar field with the complete complex numbers remain separate questions.

## A test with no named point

Fix a returned table \(K\). Write \(Q=\mathrm{Links}(K)\) for the incidence recovered from its labels. A central motion preserves every comparison label, is total and onto, and commutes with every such motion up to equality of incidence rows. The motions can be relations.

The test asks whether some central motion \(D\) has

\[
 D(x,y),\qquad D(y,z),\qquad Q(z,x).
\]

There is no distinguished point, unit norm, scalar, or assumed period in this test. [The radius calculation](ContactCentre.lean#L52) uses the return geometry to show that every witness has \(h(x,x)=1\). The proof reads the action of \(D\) on the recovered axis as multiplication by \(a\), with \(aa^*=1\). Writing \(n=h(x,x)\), incidence gives \(a^2n=-1\). Multiplication by its adjoint yields \(n^2=1\). The norm condition selects \(n=1\). Hence \(a^2=-1\) and \(a^*=-a\). This derives the radius of the witness relative to the recovered unit. It provides no external physical length scale.

[The converse](ContactCentre.lean#L75) makes this condition equivalent to the earlier unmarked four-step cycle with a live fixed point. [The same motion](ContactCentre.lean#L92) acts by the recovered phase on all points. Every four successive arrows end at a point with the original incidence row. Row agreement allows distinct names for the same point. [The marked version](ContactPhase.lean#L33) can use any radial dilation at the unit. Its middle point itself represents the phase. [One phase works everywhere](ContactOperators.lean#L45). Put \(w=av\). Then
\[
 C_{av}=a B_v,\qquad C_{av}B_u=B_v C_{au},\qquad C_{av} C_{au}=-B_v B_u.
\]
The two spatial directions are orthogonal for the symmetric part of \(h\). Their Hermitian pairing need not vanish. The [orthogonality calculation](fold/JointOrthogonal.lean#L115) also recovers the phase from that orthogonality together with opposite spatial squares on one nonzero direction.

## From one comparison at a time to an entire history

[The local condition](ContactIncidence.lean#L34) uses only binary incidence. Whenever \(D(x,y)\) and \(Q(y,t)\) hold for a dilation, some dilation \(T\) used twice from \(x\) reaches a point incident with \(t\). The witness may depend on every input. Dilations are total radial relations satisfying the existing parallel comparison law.

* Under `Start Q e f o`, [local and global](ContactIncidence.lean#L104) are equivalent. For each \(D\), a single \(T\) works on the whole table at once, to equality of endpoint rows.
* For a returned table this is equivalent to [history extension](ScriptSignHistory.lean#L35). Every finite nonempty collection of linked pairs admits a fresh pair whose two components, applied twice, reproduce all arrows of some old pair with exact endpoints. [Transfer](ContactLeast.lean#L82) extends this equivalence to orbit sources. This statement concerns the specified finite histories.
* [The thermal equivalence](ContactOperators.lean#L72) splits the local condition into the phase test and responses at arbitrarily large indices for each point. The response parameters are \((2^{k+1}+1,2^{k+1})\). The single contact alone has only been used to establish the phase. The argument supplies no cosmological dynamics.
* [A second equivalent history test](ContactLabels.lean#L122) examines only the output column determined by a constant row. Its intermediate point is itself represented in that column.

## Why the cubic is least in this class

For fixed \(Q,e,f,o\), [the competitors](ContactMinimum.lean#L31) are recognized, diagonally closed expansions with two different nonorigin axis inputs whose entire unit-column output is the singleton unit. Other cells may have multiple values. The comparison uses the recovered order \(d\preceq t\) when \(t=d+r\) for a represented norm \(r\). [Leastness](ContactLeast.lean#L31) compares every marked reading against every reading of every candidate, including itself. This forces a single marked value.

[The lower bound](ContactMinimum.lean#L38) excludes the first power because its only shifted unit preimage is the origin. The second power has at most one nonorigin preimage. Every remaining marked value is at least the third doubling. The cubic attains the bound. The [shifted unit calculation](ContactThree.lean#L116) identifies a non-self-adjoint unit preimage with existence of a square root of minus three. On this branch a self-adjoint square root of three is equivalent to the phase. [A single response](ContactThree.lean#L216) with parameters \((3,2)\) at squared radius two supplies the normalization.

[Construction](ContactLeast.lean#L55) starts from `Start Q e f o` and `contact_repeat Q`. It gives both signed tables, returns the original incidence, and proves that the compact table uniquely minimizes the marked reading. Uniqueness means entrywise agreement for these marks and this comparison class. [The equivalence](ContactLeast.lean#L66) on a supplied table is

```lean
(ReturnsAt K e f o ∧ script_sign_history K) ↔
  contact_repeat (Links K) ∧ contact_least (Links K) K e f o
```

No four-family classification occurs in the proof. The admissible class and the comparison order matter. [Preservation](ContactLeast.lean#L88) identifies the transports and linked pairs of an orbit source with those of the chosen table. Equality of every old table label additionally requires exact return.

## What still enters

The three new definitions name the candidate class, its minimum and the local repeat test. The original `Start` consists of `WeakSketch`, `Commute` and `ContactUnit`. Its twelve component claims use nineteen names. [The earlier component proof](fold/JointFold.lean) records them and agreement with the reconstructed table. The new [finite recording](ContactSelectionEntry.lean#L41) covers the conditions and the recording equivalence itself. It takes a proof of the proposition, including any hypotheses in that proposition. Reading the record recovers the same statement. This does not independently justify its premises or eliminate Lean's inference rules.

[Two models](ContactSelectionEntry.lean#L70) delimit the result. A real example has exact return, continuing histories in the earlier sense, and both individual operator types. It has a one-step antipodal contact and admits no such two-step dilation at the unit. Thus exact return and the original start tests alone do not entail the stronger condition. A constructed countable example has both new conditions while failing `Repeat.Law`. Neither nonemptiness alone nor these tests have been shown to select complete ℂ or a unique mathematical universe.


## What was reduced

The earlier [six tests](JointSelection.lean) and [four tests](ContactSelect.lean#L49) characterize the same conjunction of exact return and history extension as the two formulas above. The new formulation trades a numerical bound for a comparison across a whole class of tables. It reduces the number of separate tests and removes an explicit degree cutoff. The two formulas still have internal structure. The proof does not establish that they form a logically independent or smallest possible set of premises.

Here are the three added definitions and where their content enters.

| Definition | Mathematical content | Status |
|---|---|---|
| [`contact_repeat`](ContactIncidence.lean#L34) | A single old incidence can be reached by a repeated dilation. | Equivalent to history on orbit sources. Fails in the real model. |
| [`contact_candidate`](ContactMinimum.lean#L31) | A recognized expansion has two distinct live inputs reproducing exactly the unit label. | Follows from return with history. Forces the lower bound. |
| [`contact_least`](ContactLeast.lean#L31) | Every marked reading is below or equal to every competing one. | Constructed from `Start` with repetition. A condition to check when the input table is already supplied. |

### Original conditions

In the [component theorem](fold/JointFold.lean#L69), each `R` applies the finite recording operation at depth `n`. The first twelve slots give `Start`. The last compares the given table to the reconstruction.

```lean
    let Q := Links K
    let R := fold_record K n
    ReturnsAt K e f o ↔
      R (Origin Q o) ∧ R (¬ Origin Q e) ∧
      R (∀ a x, Radial Q e a → Q a x → Q x a) ∧ R (DistinctAxis Q e) ∧
      R (Detects Q e f) ∧ R (ExchangeAxes Q e f) ∧ R (Homogeneous Q e) ∧
      R (∃ M, Slide Q f M ∧ M o e) ∧ R (∀ x, ∃ a, Radial Q e a ∧ NativeIncidencePlane.Same Q e a x) ∧
      R (WeakPivotMoves Q e o) ∧ R (Commute Q) ∧ R (ContactUnit Q e) ∧
      R (Agree K (Build Q e f o))
```

The following dependency table is taken from the pinned inventory in [JointAdjoints.zip](JointAdjoints.zip). The nineteen names are unchanged.

| Name | Kind | Other names used directly |
|---|---|---|
| `Bridge` | structure | — |
| `CommonNeighbor` | definition | — |
| `Commute` | definition | `Generation.Parallel`, `Origin`, `SameRow` |
| `ContactUnit` | definition | `Turn` |
| `Corner` | definition | `Same` |
| `Detects` | definition | `Origin`, `Radial` |
| `Direction.Homogeneous` | definition | `Bridge`, `Radial` |
| `DistinctAxis` | definition | `Radial`, `SameRow` |
| `Generation.Parallel` | structure | `Origin`, `Same` |
| `Generation.Slide` | structure | `Generation.Parallel`, `Same` |
| `OrbitPlane.ExchangeAxes` | definition | `Bridge`, `Corner`, `Radial` |
| `Origin` | definition | — |
| `Radial` | definition | — |
| `Same` | definition | `Radial` |
| `SameRow` | definition | — |
| `Start` | definition | `Commute`, `ContactUnit`, `WeakSketch` |
| `Turn` | definition | `Generation.Parallel`, `Origin`, `SameRow` |
| `WeakPivotMoves` | definition | `CommonNeighbor`, `Generation.Parallel`, `Origin`, `Radial` |
| `WeakSketch` | structure | `Detects`, `Direction.Homogeneous`, `DistinctAxis`, `Generation.Slide`, `OrbitPlane.ExchangeAxes`, `Origin`, `Radial`, `Same`, `WeakPivotMoves` |

## Verification

The separate build and combined replay agree on all 56 named theorems and three definitions in 13 new modules. All have empty axiom lists. All 406 earlier Lean files match the archived snapshot byte for byte. The full replay retained the previous 15,610 submitted declarations and added 59 local declarations and two upstream theorems, `DiagonalClosed.extensional` and `probe_adjoint_iff`.

| Check | Observed result |
|---|---|
| Submitted declarations | 15,671 including 11,855 theorems |
| Additional kernel-generated recursors | 252 |
| Imports in the replay environment and trust level | Both zero |
| Mathlib imports, axioms, and proof placeholders in the checked closure | None |
| Deliberately invalid proof | Rejected |
| Universal finite-depth records under `WholeComparison` | Checked for all 11,855 theorems, including the recording rule |
| Historical comparison across 42 reports | 4,982 older theorem names outside the submitted closure, including 2,718 with reported axiom dependencies |

Use `python3 -B check_contact.py` for an offline check of the archived results and `python3 -B check_contact.py --pack` to package them. [The archive of the previous stage](JointAdjoints.zip) includes the original assumption inventory, historical results and the 406 prior Lean files. The new files form a separate extension of that snapshot.

For a fresh replay run the commands below in this directory within the original verification tree, using its pinned sibling dependencies and Lean 4.29.1. The external build uses the predecessor's `lean.sh`. Its Lean system path is specific to the original machine. The source archive contains no local compiled objects.

```sh
ulimit -s 65520
python3 -B replay_contact.py
python3 -B contact_inventory.py
python3 -B check_contact.py
```

The runner concatenates local sources in dependency order. It elaborates against `TurnAdjoint`, `GrowthModel` and Lean, then resubmits the dependency closure to an empty environment at trust level zero. It checks the regenerated declarations, rejects an intentionally corrupted proof, and checks theorem recordings against the replayed constants. The [independent build report](contact-modules.json) checks the same local declarations via separate modules. To reproduce it in a workspace that has the previous stage compiled, run `python3 -B verify_modules.py`. It uses temporary compiler output. The new module names are checked against the previous import graph to prevent name collisions.

The [complete submitted type inventory](contact-closure.json) includes imported supporting lemmas. Its historical comparison concerns declaration names. The older reports in the baseline include results outside this replay, some with standard axiom dependencies. The replay does not establish a foundation for all those older developments. The Lean kernel, inductive types and the rules of its type theory remain the metalogical basis.
