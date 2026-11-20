# Internal interpretation and Gödel obligations

Updated October 28, 2026. The latest eight modules add 103 theorems. The
unchanged `TraceProof` checker now has its own exact arithmetic graph and
accepted, coded derivations of its own numeral checker instances. Its own closed
diagonal sentence is true and neither it nor its negation has a certificate.
Actual stored syntax, truth, unprovability and full reproductive histories are
proved for that checker, preserving the original source and admission condition.

Kernel equality and inequality are now preserved and reflected along the actual
orbit under the existing valid-frame criterion. Event-certified satisfaction
is explicitly characterized by original source admission and native arithmetic
truth. This conjunction does not supply an arithmetic source-admission atom or
an internal authority theorem. The current inventory is 48 independent modules,
839 explicit declarations and 599 theorems. The
[self-representation review](self-representation-review.md) records the exact
implemented scope and remaining internal derivations.

The preceding finite-verification stage added five modules and 54 theorems.
It preserved `NProof` and supplied a separate sound `TraceProof` extension,
exact old-checker graph instances, and actual formula/certificate packets.
That stage had 40 modules, 710 declarations and 496 theorems; its
[blueprint review](internal-representation-review.md) remains historical evidence.

The earlier October 28 quantified stage added five modules and 69 theorems:
the seven-rule `NProof` calculus, capture-aware formula substitution, soundness
and an exact arithmetic checker graph, a closed true sentence with neither it
nor its negation certifiable, and actual stored code/truth/unprovability.
It extended the October 27 formula stage's 60 theorems for reversible syntax
coding, numeral binding, arithmetic diagonal-code graphs, scoped native semantic
diagonalization and stored formula/valuation carriers. The earlier recursive
checker and substitution trace formulas remain suppliers; prior Lean suppliers
are unchanged.

All meanings use the existing kernel-generated section carrier, and every
represented witness retains the full state and original admission condition.
No semantic model, soundness/consistency field, proof-status oracle or additional
admission filter is supplied. Logicality stays independent, with no growth
condition. **The specified calculus, its stored semantic Gödel proof/status
witness and coded certificates for its exact checker instances are proved.**
Certificate existence is established; an extracted total proof-search program is
not claimed. The extension's own arithmetic checker graph and instance
self-representation are now proved. Internal provability conditions and
diagonal derivations, intended-theory
identification, recursive native algorithm execution and internal authority
remain distinct obligations. The evaluator's no-promotion
and basis-exclusion theorems do not by themselves prove that an internal authority
assertion is underivable or that a semantic theory extension changes the kernel.

The preceding admission-reflection, whole-witness and additive-fragment results
are retained unchanged and summarized first below.

## Admission reflection, without assuming input admission

For every whole candidate state `s`, the new theorem is

```text
Admissible (successor s) ↔ Admissible s
```

This strengthens the existing forward-reproduction theorem, which starts with
an admitted input. The reverse implication does not assume the input's frame is
unit or its internal kernel is the selected kernel.

Write `r = Σᵢ normSq(s.directionᵢ)` and `δ = s.phase`. The **actual** generated
return obeys

```text
Σᵢ normSq((successor s).directionᵢ) = normSq(δ) · r³.
```

The phase is unchanged. A valid output frame therefore gives `normSq(δ) = 1`
and `r³ = 1`, hence `r = 1`. The recovered input frame makes this same return
unitary by the existing `sharedReturn_unitary` theorem. Its inverse recovers the
input kernel from the output kernel. The existing exact unitary kernel-invariance
proof then identifies the input kernel with the selected kernel. Input admission
follows by the already established `admissible_iff`; nothing is filtered out.

Iteration yields, for every candidate and every natural number `n`,

```text
Admissible (orbit n s) ↔ Admissible s
Reproduces (orbit n s) ↔ Reproduces s.
```

This is a no-admission-promotion result for the **actual full evaluator**. It is
not a theorem about unprovability in an unspecified formal system. It covers
both compactness signs and retains all state content.

Source: [AdmissionReflection.lean](../../Drk/Papers/Logicality/AdmissionReflection.lean).

## Whole witness, same internal kernel, same history

`evaluateWitness s p` invokes the existing construction's evaluator with
`s.kernelIn`, the same state `s`, and an allowed presentation of **every** indexed
section. No witness author supplies an action or a semantic interpretation.
The evaluation is proved equal to the actual returned kernel and whole successor,
and is independent of which allowed expansions are used.

The new exact criterion is

```text
Output s y ↔ evaluateWitness s p = y ∧ Admissible y.2.
```

The right side does not assume input admission: it is recovered by the reflection
theorem. The left side remains definitionally the full existing reproductive
specification. Thus the criterion keeps every companion, kernel, frame and content
clause. It is not a replacement based merely on the shape of a returned pair.

An admitted evaluated witness returns its input's internally carried kernel and
stores that same kernel in its successor. Every evaluated history with admitted
initial state is proved to satisfy the full specification at every step; all
later admissions are derived. The existing history-uniqueness proof identifies
both its state sequence and its returned-kernel sequence. Full-event derivations
also preserve and reflect admission and preserve that internal basis.

`distinct_basis_excludes_output` proves that returning a kernel different from
the selected basis cannot satisfy the full output specification. It does not
supply the separate interpretation needed to turn a stronger formal theory
`F⁺` into a distinct kernel `K⁺`.

Source: [WitnessEvaluation.lean](../../Drk/Papers/Logicality/WitnessEvaluation.lean).

## Native sentences, proof checking and truth

The native instance has exactly the existing construction parameters
`Datum compact ℕ`. Both signs remain available, and its domain contains **all**
full admitted states with countably indexed section content. The index type names
content; it does not replace the state space with syntax.

`NativeEquations.Term` is generated by zero, section references, addition and
negation. An equation is a pair of these terms. References name `s.content i`;
addition and negation are the actual operations of the kernel-generated section
span. `denote s t` therefore takes no atom valuation or external model. This
earlier fragment consists of equations with state-resolved references; the
later quantified arithmetic grammar is described below.

`Holds s e` is equality of the computed native sections. Equivalently, their
native residual section is zero. Linearity of the **actual** section transport
proves `denote_successor` and `residual_successor`. The existing unitary-return
proof then gives truth preservation **and reflection** under successor and every
admitted whole-state history.

The executable normalization checker calculates integer coefficients over the
finite set of occurring indices. Its exact adequacy theorem is:

```text
check e = true ↔ ∀ s, Admissible s → Holds s e.
```

Soundness uses the native linear combination. Completeness uses full native
states with the selected kernel, a unit carried frame, and a single origin
kernel section. Their admission and full reproductive events are proved
(`separatingState_admissible`, `separatingState_reproduces`), and evaluation of
that section at the origin recovers each coefficient. These are reproductive
states of this same construction, not auxiliary weak models or counterexamples.

This checker certifies **universally valid additive identities**. It is not a
decider for every equation true in one particular state, nor for arithmetic
truth. A certificate here is syntax accepted by proof by normalization; no
separate derivation-tree language or assumed provability status is asserted.

[NativeEquations.lean](../../Drk/Papers/Logicality/NativeEquations.lean) contains
these meanings and adequacy proofs. [NativeCoding.lean](../../Drk/Papers/Logicality/NativeCoding.lean)
adds terminating executable term/sentence encoders and decoders, proves
`decode (encode x) = some x` and code injectivity, rejects malformed codes, and
connects the coded checker to the same native validity theorem.

## Faithful representation in the whole reproductive state

`pack s e` uses the existing full construction with section index type
`ℕ ⊕ Fin 4`. The kernel and entire carried frame are retained; every original
section appears under its original natural-number index. The four additional
sections are computed as follows:

| Slot | Native section |
| --- | --- |
| 0 | Sentence code times the origin kernel section, which is the constant one section. |
| 1 | The left term's actual meaning in `s`. |
| 2 | The right term's actual meaning in `s`. |
| 3 | The difference of those meanings. |

`erase_pack` recovers the entire original state. `pack_code` recovers the code as
its exact complex scalar at the origin, and `pack_injective` proves that the
representation retains both the original state and the complete equation syntax.
There is no supplied truth bit: slot 3 is calculated from native sections.

The essential bridges are:

```text
Admissible (pack s e) ↔ Admissible s
successor (pack s e) = pack (successor s) e
Event (pack s e) (pack t e) ↔ Event s t.
```

The last line uses the original **full** `Specification`, including all companion,
kernel, frame and finite-expansion clauses. The successor equality compares every
whole-state field and is proved even off the admitted domain. Full histories
commute with the representation; the code is retained and truth is preserved
and reflected. Checker acceptance is equivalent to the stored residual being
zero in every admitted native state.

The image of `pack` identifies representations; it is **not** a new admission
condition. Nor is scalar recovery from the represented code a claim of an
executable parser on arbitrary complex-valued native states. The executable
parser operates on natural-number codes. The reproductive action is proved to
transport the interpreted representation; it has not been proved to execute
that parser or the recursive normalization algorithm internally.

Source: [InternalEquationPacket.lean](../../Drk/Papers/Logicality/InternalEquationPacket.lean).

## Effective substitution with a native meaning

`substituteCode` decodes, substitutes one section reference and re-encodes,
rejecting malformed inputs. `instantiate s i a` replaces exactly `s.content i`
with the native meaning of `a`, preserving the kernel, frame and all other
sections. The semantic substitution lemma is derived by structural induction:

```text
denote s (substitute i a b) = denote (instantiate s i a) b.
```

Instantiation preserves and reflects the same admission condition and commutes
with the entire actual successor. Checker acceptance is preserved by effective
substitution, using native adequacy and that admission equivalence. No new
transition law or semantic interpretation is installed in the datum.

This stage proves syntax substitution and its interpretation in native content.
The arithmetic graphs for the later arithmetic and quantified syntax are
constructed below; they do not follow from this transport theorem alone.

Source: [NativeSubstitution.lean](../../Drk/Papers/Logicality/NativeSubstitution.lean).

## Native numeral arithmetic

[NativeArithmetic.lean](../../Drk/Papers/Logicality/NativeArithmetic.lean) derives
its operations from the same origin kernel section `K(·, 0) = 1`. A scalar
section is `c • K(·, 0)`; its scalar is read by native evaluation at the origin.
`naturalSection n` is the numeral section. Its zero, successor, addition,
injectivity and multiplication laws are proved. Thus different numerals are
actually distinguished in the native carrier; their meaning is not stipulated
by an external arithmetic model.

The section product is the existing scalar action using the first section's
origin value. On scalar sections it is exactly scalar multiplication. Both this
operation and the constant-component readout commute with the **actual** return,
because that return fixes the chart origin and the origin kernel section.

`ATerm` has natural literals, indexed references, addition and multiplication.
Its native interpretation uses those operations. References read the constant
component of existing content. This is a **numerical readout language**; the
original additive language still reads the whole section. No equality of origin
values is promoted to equality of arbitrary original sections. All original
content and its genuine transformation remain in the full state.

In particular, a reference may read any complex scalar; it is not asserted to be
a natural number. Natural literals form a proved faithful subfamily. Closed
expressions evaluate by a terminating algorithm, and `denoteA_closedValue`
identifies each successful numerical calculation with the corresponding native
numeral section. These results do not supply quantification over natural numbers,
Peano induction, or a claim to derive Lean's foundational natural-number type
from reproduction.

Replacing one native section by a computed arithmetic meaning preserves exactly
the original admission condition and commutes with the full successor. The
arithmetic substitution lemma and truth-transport result are derived from these
same native meanings.

## Numerical substitution and explicit proof checking

[ArithmeticCoding.lean](../../Drk/Papers/Logicality/ArithmeticCoding.lean) adds
reversible numerical codes for these arithmetic terms and equations.
`numericalSubstitutionCode i c n` inserts the **literal numeral** `n` at reference
`i` in the equation decoded from `c`. It is not the insertion of a variable with
index `n`. Its native meaning is proved to be replacement of the corresponding
section by `naturalSection n`.

[ArithmeticProofChecking.lean](../../Drk/Papers/Logicality/ArithmeticProofChecking.lean)
now has actual finite `AProof` objects. The executable checker handles reflexive
equality, checked closed calculations, symmetry, transitivity with matching
middle terms, addition and multiplication congruence, substitution, and addition
commutativity. Every rule's native soundness is proved by induction on the checked
proof object. No axiom set or semantic soundness premise is supplied. This is an
explicit equational calculus, distinct from the earlier normalization certificates.

Term, equation and proof coding round-trip and are injective. Given two raw
numbers, `checkArithmeticProof` parses the proof and claimed equation and checks
that the inferred conclusion matches. Its soundness theorem supplies the decoded
equation and native truth; no parsed proof or interpretation assumption is an input.
`checked_literals_equal` proves that an accepted equation between numeral literals
has equal numbers, using the native injection and an actual reproductive state.
This is a fact about this fragment, not an incompleteness or universal consistency
claim.

Numerical substitution updates **both** codes. The proof-code operation is the
explicit numerical expression dictated by the instantiation constructor:

```text
numericalProofCode i p n = 8 * pair(i, pair(4*n, p)) + 6.
```

`checked_numericalCodes` proves that accepting arbitrary input proof/equation
codes implies acceptance after their coordinated numerical substitution. It does
not need a premise that the caller supplied canonical parsed syntax.

`selfSubstitutionCode c` substitutes the numeral `c` at reference zero in the
equation with code `c`. Its decoding and native meaning are proved, and an accepted
proof transforms into an accepted proof of this self-instance. This is the
**diagonal substitution operation**, not the logical diagonal lemma. In general
the inserted code names the original equation, not the resulting self-instance;
we do not claim that the latter thereby asserts its own unprovability.

## Full arithmetic witnesses and histories

[ArithmeticWitness.lean](../../Drk/Papers/Logicality/ArithmeticWitness.lean) uses
the same full construction with index type `ℕ ⊕ Fin 5`. Every original section,
the kernel and the entire frame are retained. Five additional native sections
carry the equation code, proof code, two computed meanings and their difference.
The representation is injective in **all three** of the original state, equation
and proof. No externally assigned truth or proof-status bit is stored.

The representation preserves admission exactly and commutes with the entire
successor. `arithmeticPacket_event_iff` proves equivalence using the original
full `Specification`, retaining all companion, kernel, frame and finite-expansion
requirements. The existing recursive domain and history proofs are its suppliers.

The principal endpoint is `checkedCode_reproductiveWitness`: from an admitted
full native state and actual acceptance of two raw numerical codes, it constructs
their decoded equation/proof witness, proves the full specified event and proves
that its native truth residual vanishes. Checked witnesses continue through the
actual reproductive history. `checked_selfInstance_reproduction` provides this
same full event for the coordinated numerical self-instance and transformed proof.

Proof-checker acceptance is not redefined as admission. The full native domain
remains unchanged, and the representation image is not an admission filter.
The checker is an executable Lean function with a proved native interpretation
and full-event realization of its checked conclusions. A reproductive step is
still not proved to execute its parsing/checking algorithm. The later recursive
trace stage supplies its exact arithmetic graph, and the representation stage
below supplies finite derivations for the supported closed graph instances.
These are additional constructions, not consequences of transport alone.

## Native calculation and arithmetic graph extension

This earlier four-module stage added 47 theorems. It retained every preceding supplier
unchanged, with the same full specification and reproduction-selected domain.

`NativeExecution.lean` uses the existing full state with section index
`ℕ ⊕ ℕ`: the left side retains **every** source section and the right side is
native working registers. `writeArithmetic` computes `denoteA` from actual
register sections before writing its result. `runNative_prepare` proves exact
complete-state equality with the executable numerical register run. This
simulation is derived from native addition, multiplication and faithful numerals;
it is not the definition of native execution. `sourceView_runNative` proves
source recovery after every finite program. Admission is preserved exactly,
and `runNative_event` proves covariance with the original complete specified
reproductive event.

`checkClosed_iff_nativeExecution` identifies the existing closed-equation checker
with two native register calculations, a closed-syntax check and equality of the
resulting sections. It holds for every original candidate state and both signs.
It rejects open references even when their current values happen to agree. A
register write is a calculation on content; **it is not declared to be the
reproductive successor**. Compatibility with that successor does not prove that
a reproductive step runs the whole decoder/checker. The native interpreter uses
mathematical section operations and is a Lean `noncomputable` definition; the
numerical interpreter is executable, and their exact simulation is kernel proved.

`NativeQuantifiers.lean` derives the numeral family as the least family of native
sections containing zero and closed under adding the existing kernel origin
section. Every member is uniquely an already-proved `naturalSection n`. This is
a range for arithmetic quantification, **not** a new admission filter or a claim
that all original sections are natural-valued. `NativeFormula` directly uses
native equality and quantifies over these generated sections. There are no
proof-checker, substitution, truth or provability atoms. Its numerical comparison
specification is justified by `nativeFormula_prepare` for complete states retaining
arbitrary original content. `nativeFormula_event` and
`preparedFormula_reproduction` supply the full reproductive correspondence.

`ArithmeticRelations.lean` expands the following into that arithmetic language:

- Strict order, with a fresh bound register and a proved noncapture lemma.
- Both polynomial branches of the **existing** `Nat.pair` encoding.
- Quotient/remainder via `n = d*q+r` and `r < d`, rejecting a zero divisor.
- The complete numerical proof-code operation
  `8 * pair(i, pair(4*n, proofCode)) + 6` on arbitrary raw codes.
- The literal/reference cases of term substitution, including matching and
  nonmatching variable indices.

The proof-code graph preserves existing checker acceptance together with the
existing equation-code substitution (`native_numericalProof_preserves_check`).
The recursive binary term cases are expanded in the finite-trace formulas
described below, using these same arithmetic code graphs.

`CheckerClauses.lean` proves that every natural number is a valid term code for
the **current four-tag encoding**, and derives decoder canonicality. Consequently
its reflexivity formula needs no term-well-formedness assumption. The central
result is exact on all raw inputs:

```text
NativeFormula (prepareRegisters s ρ) reflexivityFormula
  ↔ checkArithmeticProof (ρ 0) (ρ 1) = true ∧ ρ 0 % 8 = 0.
```

This arithmetizes the actual reflexivity checking clause, including rejection of
a wrong conclusion. The existing `checkedCode_reproductiveWitness` then provides
the full specified witness. These are graph-interpretation theorems. At this
stage no quantified derivability theorem was supplied or assumed. The separate
`TraceProof` construction below establishes finite derivations for true closed
formulas in the supported trace fragment.

## Uniform recursive trace formulas

`TraceSequence.lean` expands beta lookup into pairing and quotient/remainder
formulas, with fresh local registers. The pinned mathlib `Nat.unbeta` construction
proves that every finite natural sequence has a code; no coding-completeness
hypothesis is supplied. This uses the existing package revision and adds no package.

`ClosedEvaluationTrace.lean` represents every recursive closed evaluation.
Result code zero means failure, while `n + 1` means success with value `n`.
References and failed subcomputations are covered. `SubstitutionTrace.lean`
represents substitution of an arbitrary term into an arbitrary term, including
both recursive binary constructors. Its table bounds input indices only;
replacement and output sizes remain unrestricted. `EquationSubstitutionTrace.lean`
applies this graph to both sides and proves exact equivalence with the existing
`numericalSubstitutionCode` after inserting the actual numeral term code.

`ProofCheckTrace.lean` first proves exact correspondence of finite inference trees
with the existing checker and expands each of its eight rules arithmetically.
`UniformProofTrace.lean` assembles the clauses into **one fixed finite formula**.
The proof table uses zero for skipped rows and conclusion-code-plus-one for used
rows. The root and every used child must be positive. All used child proof codes
are strictly smaller, so strong induction proves checker soundness. Completeness
constructs a beta table from actual inference results, with failure encoded as
zero. Closed and instantiation rules call the proved recursive evaluation and
substitution formulas; transitivity checks the exact syntactic middle term.
Neither local rule predicates nor recursive functions become new formula atoms.

The resulting statements characterize the original functions, including rejection:

```text
numberFormula ρ substitutionTraceFormula
  ↔ ρ 3 = termSubstitutionValue (ρ 0) (ρ 1) (ρ 2)
numberFormula ρ numericalEquationSubstitutionFormula
  ↔ numericalSubstitutionCode (ρ 0) (ρ 2) (ρ 1) = some (ρ 3)
numberFormula ρ uniformProofTraceFormula
  ↔ checkArithmeticProof (ρ 0) (ρ 1) = true
```

Native interpretation uses `prepareRegisters`, which retains the original kernel,
frame and every source section. For every admitted source state, the prepared
witness and its actual successor satisfy the complete existing reproductive
event. These are native graph-interpretation theorems with full-datum
correspondence. The later `TraceProof` extension derives supported closed graph
instances. Identification of the reproductive successor with recursive algorithm
execution remains open.

## Quantified coding, binding and stored semantic diagonalization

The [submitted completion proposal](proposal-review.md) contains a useful numeral
binding shortcut. `bindNumeral i n φ` is the finite wrapper
`∃ rᵢ, (rᵢ = n ∧ φ)`. Its native and numerical meanings equal those of the original
body after updating the selected register, including correct inner-binder
shadowing. This realizes numeral instantiation without a recursive syntax rewrite.
The wrapper does not supply general substitution of arbitrary open terms.

`FormulaCoding.lean` gives the existing quantified grammar a reversible five-tag
coding and proves total decoding on raw naturals. `FormulaDiagonal.lean` expands
the binding prefix's code into fixed arithmetic formulas using the existing
piecewise pairing graph. No substitution or proof predicate becomes an atom.
For every target, its diagonal equivalence explicitly updates register 0 to the
template code and register 1 to the resulting formula's code. The graph's local
registers do not bind occurrences in the sibling target.

`FormulaScope.lean` computes the actual free registers and proves that meaning
depends only on them. It derives

```text
free(diagonalFixedPoint Ψ) = erase 0 (erase 1 (free Ψ)).
```

If the only free register of `Ψ` is its code input 1, the resulting `G` is a
closed sentence and

```text
numberFormula ρ G ↔ numberFormula (update ρ 1 (encodeNFormula G)) Ψ.
```

The scope restriction is a checkable property of syntax. The unrestricted theorem
retains both updates instead of silently dropping the register-0 assignment.
These are native semantic equivalences; internal derivability of the equivalence
in a quantified proof calculus is a separate target.

`FormulaWitness.lean` puts the actual formula code in native register 0 and every
valuation entry in register `n + 1`, retaining the original kernel, frame and all
source sections. Both source and valuation and the whole formula are recoverable;
the representation is injective. `StoredFormulaHolds` checks equality with a full
native numeral section, decodes that actual code, then applies `NativeFormula` to
the shifted valuation view. No truth/status bit is stored and the representation
image is not a new admission filter. Complete source admission, successor, event,
history and four-return correspondence are proved.

The stored diagonal theorems connect this carrier to the closed semantic fixed
point. For every admitted source, the same full reproductive event carries its
actual syntax code and the exact target/truth equivalence. Stored code and truth
are also preserved and reflected for every admitted candidate in this carrier,
using injectivity of the actual unitary section transport rather than equality
of origin readouts alone. The target is not assumed to be a provability predicate
or to be true.

The proposal's `checkQProof` accepts only atomic equalities and rejects every
quantified or connective formula by its tag. Its proposed unprovability proof
uses that restriction. It is not installed as the intended internal calculus.
The [review and checked diagnostics](proposal-review.md) concern that specific
checker and make no counterexample claim about the full reproductive datum.

## Earlier quantified extension (2026-10-28)

The [quantified implementation](quantified-incompleteness.md) defines a
seven-rule proof calculus with genuine existential introduction and universal
generalization, proves its soundness and exact arithmetic checker graph, and
constructs a closed true sentence with neither it nor its negation certifiable.
Its stored code, native truth and unprovability have full reproductive witnesses.
The exact diagonal-wrapper acceptance regression rules out the earlier
atomic-tag shortcut. The source-admission and returned-basis theorems apply to
this actual stored witness and to accepted quantified formulas.

This historical stage had 35 modules, 640 declarations and 442 theorems. Its
semantic diagonal/status proof remains unchanged by the following extension.

## Historical finite trace derivations and coded certificate packets (2026-10-28)

The [representation extension](internal-representation-review.md) adds
`BoundedProofChecking.lean`, `TraceScope.lean`, `TraceFormulaDerivations.lean`,
`TraceProofCoding.lean` and `InternalRepresentation.lean`. The old `NProof`
syntax, codes and checker are preserved. `TraceProof` embeds old derivations
and adds checked closed comparisons and finite bounded-row certificates.
Every bounded certificate must provide exactly one correct numeral instance
for each row through its inclusive bound. Explicit binder indices preserve
the actual substituted formulas, including their original comparison binders.

The syntactic trace-fragment recognizer checks freshness and scope, and its
completeness theorem proves that every true closed supported formula has a
finite accepted derivation. Truth is a premise of that metatheorem, never an
executable checker branch. The actual expanded `NProof` checker graph belongs
to the fragment by kernel computation. Thus `checkerInstance_codedTrace_iff`
proves the exact equivalence

```text
(∃ qCode, checkTraceProofCode qCode
  (encodeNFormula (checkerInstance pCode fCode)) = true)
  ↔ checkNProof pCode fCode = true.
```

`checkerInstance` binds the original proof and formula codes in
`uniformNProofTraceFormula`. Effective proof/list coding and decoder roundtrips
connect the derivation to the actual raw-code extension checker. The theorem
proves certificate existence using finite and existential witness selection;
it does not extract a total proof-search program. This was representation of
the old checker in the extension. At that historical stage the extension's own
arithmetic checker graph and self-representation were still open; the next
section records their construction.

`traceCertificatePacket` stores the actual formula code at register 0, its
certificate code at register 1 and every original valuation entry `ρ j` at
register `j + 2`. Every source section, kernel and frame is retained. The
existing `StoredFormulaHolds` readout uses the augmented valuation
`(qCode, ρ 0, ρ 1, …)`; original-valuation interpretation is not asserted for
arbitrary open formulas. The checker instance is closed, and any accepted
formula is true at every valuation by the proved checker soundness.

For every admitted source state, `checkNProof_traceCertificateWitness` supplies
an actual accepted certificate code and its full reproductive packet. Exact
admission correspondence, certificate/formula/valuation preservation through
histories and four-return are proved. None of these results identifies proof
acceptance with admission or supplies an arbitrary semantic model.

The following table concerns the published paper's **intended theory**.
Identification with it, the required internal provability and diagonal
derivations, recursive native checker execution and internal authority remain
separate obligations. Evaluator no-promotion alone does not establish an
arithmetic authority assertion's underivability.

## Self-representation and event-certified satisfaction (2026-10-28)

`KernelOrbit.lean` isolates the kernel clause under the existing valid frame,
using the already proved inverse-unitary admission reflection. It does not
require original admission when proving kernel equality or inequality transport.
`ReproductiveSatisfaction.lean` defines native and stored truth accompanied by
actual reproduction, proves the prepared/source equivalences, and preserves
full histories, certificate codes and all valuation entries. Admission remains
an explicit conjunct and is never inferred merely from arithmetic truth.

`TraceProofCanonical.lean` proves complete raw-code coverage, canonicality,
actual checker-result codes and strict child-code descent. Its finite tail-chain
proofs recover the actual encoded child list, exact length and every checked
row instance. `TraceConstructorGraphs.lean` represents the precise retained
binder syntax codes. `TraceProofRows.lean` and `UniformTraceProof.lean` combine
those results into one fixed arithmetic formula equivalent to the unchanged
`checkTraceProofCode` on every raw code pair.

`TraceSelfRepresentation.lean` proves that this exact formula is closed after
binding its two inputs and belongs to the existing syntactic trace fragment.
The previous completeness theorem then gives the exact same-checker result:

```text
(∃ qCode, checkTraceProofCode qCode
  (encodeNFormula (traceCheckerInstance pCode fCode)) = true)
  ↔ checkTraceProofCode pCode fCode = true.
```

This is instance self-representation for the actual checker. The certificates
are finite and executable-checker accepted; their existence proof still uses
metatheoretic witness selection, with no extracted total search program. The
checker inspects syntax and arithmetic, never a semantic truth oracle.

`GodelTraceIncompleteness.lean` constructs a fresh diagonal sentence for this
same checker. Its true/unprovable status follows from the exact graph, semantic
diagonalization and proved soundness. The old `NProof` unprovability theorem is
not used for the new sentence. Full source, sentence, truth and unprovability
carriage, complete events, histories and four-return are proved for every
admitted source in the existing arithmetic datum. Neither this result nor
self-representation asserts that `TraceProof` proves the old Gödel sentence.

## Remaining interpretation obligations

| Obligation | Established bridge | Still to construct and prove |
| --- | --- | --- |
| Internal notation and authority, Remark 3.3 | Native arithmetic and syntax, exact old/new checker graphs, same-checker instance representation and actual full-state witnesses. Event-certified satisfaction is exactly original admission plus native truth. | The paper's intended-theory identification, an internal representation of source admission, the authority assertion and its nonderivability. |
| No Metalogical Promotion, Theorem 4.2 | Admission reflection, valid-frame kernel transport, and no promotion by stored checked or true/unprovable syntax. | The represented internal authority assertion; event-level admission is not an arithmetic atom. |
| Gödel witness admission, Proposition 6.1 | Each specified checker has its own closed semantic Gödel witness; the unchanged `TraceProof` checker now represents its own accepted graph instances. Actual stored witnesses have full reproduction when their original source is admitted. | The intended-theory correspondence and the paper's witness-exclusion interpretation; internal diagonal equivalence and remaining derivability requirements. |
| Gödel II and internal reflection | Proved checker soundness, exact graph, instance self-representation and semantic diagonal equivalence. | Required internal logical inference, the same-calculus diagonal derivation, provability distribution and positive introspection (D2/D3), and the chosen consistency/reflection connection. |
| Gödel meta-basis import, Lemma 6.2 | Distinct returned kernels are excluded by the maintained specification; wrong carried kernels persist along valid-frame orbits. | Realizations of the semantic extensions and a proof that their import changes the realized kernel. |
| Recursive native execution | Straight-line native arithmetic execution and exact recursive graph interpretations. | Executable decoding, branching and table algorithms from effective primitives, with native simulation; storing an external result does not implement the algorithm. |
| Paradox and physical interpretation | Exact full-domain, internal-basis and native interpretation results. | Interpreted contradiction/status relations and the claimed physical correspondence. |

## Next construction sequence

1. Derive the required internal inference and same-calculus diagonal identity.
   An accepted concrete diagonal-code instance does not itself give that
   bidirectional internal theorem. Any new inference rule requires a specified
   executable check, proved soundness and corresponding graph updates.
2. Prove the needed internal provability-distribution/introspection and exact
   consistency or reflection connection before claiming Gödel II. Instance
   self-representation is now proved; it does not alone discharge these steps.
3. Construct effective native decoding/branching/table programs with simulation
   and full reproductive correspondence. Separate this from extracting a proof
   search program for the finite-certificate existence theorem.
4. Identify the intended theory and internal authority/source representation;
   assess semantic basis change, paradox and physical interpretation only after
   their corresponding bridges are proved. Open bridges are not counterexamples
   to the paper or to the full reproductive datum.

## Validation

The current inventory is 48 independent modules, 839 explicit declarations and
599 theorems. Every theorem is registered for axiom checking. The new checks
cover actual same-checker acceptance and rejection, all seven rule clauses,
retained binder codes, exact finite child-list length/order/endpoints and
substitution, source recovery, valid-frame kernel transport, reproductive
satisfaction and the new checker-specific diagonal witness.

The independent entry builds. All 599 theorem reports passed fresh compilation
across 12 Logicality targets, including 103 new reports and 47 regressions.
Repository `make check` passed, revalidating 413 cached targets and 4,441 reports
and running the repository diagnostics and tests. Only `Classical.choice`,
`Quot.sound` and `propext` occur in the checked axiom sets.

The compiled type/body/premise audit traversed 22,505 dependencies from 16 roots,
including 1,369 local declarations, with no missing or opaque local dependencies.
The source comparison verifies that all 109 prior mathematical suppliers,
11 prior check files and three package pins are unchanged. The entry adds eight
imports and the registry adds one 103-report target; previous registrations are
preserved exactly.

The [verification record](verification.json) records the checked source hashes,
compiled dependency and premise review, baseline continuity and import boundaries.
These checks validate the encoded propositions and reviewed scope; they do not
close the remaining paper-level correspondences.
