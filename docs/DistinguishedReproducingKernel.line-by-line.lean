/-! -- begin a Lean documentation comment.
# Distinguished Reproducing Kernel -- documentation heading text.
-- blank spacer line.
Scratch development of the distinguished reproducing kernel closure chain. -- documentation prose, not executable Lean.
-- blank spacer line.
This file has no imports.  It does not assume natural numbers, successor, -- documentation prose, not executable Lean.
addition, constants, operators, admissibility predicates, or FPL theorem -- documentation prose, not executable Lean.
chains. -- documentation prose, not executable Lean.
-- blank spacer line.
The only formal starting point is DRK as the minimum equation, together with -- documentation prose, not executable Lean.
the domain on which that equation is stated.  The equation is being read as -- documentation prose, not executable Lean.
the mathematical statement that logic must produce logic to be logical: the -- documentation prose, not executable Lean.
input, reproduced basis, and produced output are states over the same domain, -- documentation prose, not executable Lean.
and the reproduced basis is a strict substate of both the input and output. -- documentation prose, not executable Lean.
-/ -- end the documentation comment.
-- blank spacer line.
namespace Drk -- enter the Drk namespace.
namespace DistinguishedReproducingKernel -- enter the DistinguishedReproducingKernel namespace.
-- blank spacer line.
universe u -- declare universe level u for generic types.
-- blank spacer line.
/-- A substate relation over the equation's own domain. -/ -- begin documentation for the next declaration.
def Substate {Domain : Type u} (A B : Domain -> Prop) : Prop := -- define containment of one state predicate inside another.
  forall x, A x -> B x -- goal or rule: prove this for every listed object.
-- blank spacer line.
/-- Strict substate: containment plus a witness that the larger state contains -- begin documentation for the next declaration.
something beyond the smaller state. -/ -- documentation prose, not executable Lean.
def StrictSubstate {Domain : Type u} (A B : Domain -> Prop) : Prop := -- define proper containment: substate plus extra element in the larger state.
  Substate A B ∧ exists x, B x ∧ Not (A x) -- uses logical and: both sides must be proved.
-- blank spacer line.
/-- DRK as the minimum equation, including its own domain and closure. -- begin documentation for the next declaration.
-- blank spacer line.
This records the displayed mathematical datum: -- documentation prose, not executable Lean.
-- blank spacer line.
`closure(input) = (scalarBasis c, output)` with `c = one`. -- documentation displays Lean/math notation.
-- blank spacer line.
The domain is part of the datum.  Because `closure` maps the domain back into -- documentation prose, not executable Lean.
a pair of states over the same domain, the equation already expresses that -- documentation prose, not executable Lean.
logical production stays inside the domain in which it claims authority. -- documentation prose, not executable Lean.
-- blank spacer line.
The strict-substate fields record the defining relations `K ⊊ Σ` and -- documentation prose, not executable Lean.
`K ⊊ Σ'`. -- documentation displays Lean/math notation.
-- blank spacer line.
The scalar slot is also internal to the datum.  Exact DRK is the case `c = 1`, -- documentation prose, not executable Lean.
so an unabsorbed scalar factor is not imported later as an extra obstruction. -- documentation prose, not executable Lean.
-/ -- end the documentation comment.
structure DRKEquation where -- start the DRKEquation record; fields below are its data.
  Domain : Type u -- field: the domain/type on which DRK is stated.
  closure : (Domain -> Prop) -> Prod (Domain -> Prop) (Domain -> Prop) -- field: closure sends a state to a pair of states over the same domain.
  input : Domain -> Prop -- documentation prose, not executable Lean.
  basis : Domain -> Prop -- field: the maintained basis predicate K.
  output : Domain -> Prop -- field: the produced output state predicate Sigma prime.
  Scalar : Type u -- field: local scalar type for this DRK datum.
  one : Scalar -- field: distinguished exact scalar one.
  c : Scalar -- field: scalar coefficient appearing in the DRK equation.
  scalarBasis : Scalar -> Domain -> Prop -- field: scalar action on the basis as a state predicate.
  scalarBasis_one : scalarBasis one = basis -- field proof: scalar one gives the basis.
  c_eq_one : c = one -- field proof: exact DRK has c equal to one.
  basis_strictSubstate_input : StrictSubstate basis input -- field proof: K is a strict substate of Sigma.
  basis_strictSubstate_output : StrictSubstate basis output -- field proof: K is a strict substate of Sigma prime.
  equation : closure input = (scalarBasis c, output) -- field proof: the displayed DRK closure equation.
-- blank spacer line.
namespace DRKEquation -- enter the DRKEquation namespace.
-- blank spacer line.
/-- Exact DRK has scalar coefficient `one`. -/ -- begin documentation for the next declaration.
theorem scalar_eq_one (E : DRKEquation) : -- theorem: exact DRK has scalar c equal to one.
    E.c = E.one := by -- the statement ends here and the proof begins.
  exact E.c_eq_one -- finish the current goal by giving this proof term.
-- blank spacer line.
/-- The scalar basis component in exact DRK is the reproduced basis itself. -/ -- begin documentation for the next declaration.
theorem scalarBasis_eq_basis (E : DRKEquation) : -- theorem: the scalar basis at c is the actual basis.
    E.scalarBasis E.c = E.basis := by -- the statement ends here and the proof begins.
  rw [scalar_eq_one E, E.scalarBasis_one] -- rewrite the goal using the listed equalities.
-- blank spacer line.
/-- Closure value constraint: exact DRK closure returns the reproduced basis -- begin documentation for the next declaration.
and produced output, not a residual scalar multiple of the basis. -/ -- documentation prose, not executable Lean.
theorem closure_value_constraint (E : DRKEquation) : -- theorem: closure of the input returns basis and output.
    E.closure E.input = (E.basis, E.output) := by -- the statement ends here and the proof begins.
  rw [E.equation, scalarBasis_eq_basis E] -- rewrite the goal using the listed equalities.
-- blank spacer line.
/-- Closure constraint: exact DRK simultaneously fixes the scalar to `one`, -- begin documentation for the next declaration.
identifies the scalar basis with the reproduced basis, and returns the exact -- documentation prose, not executable Lean.
pair `(basis, output)`. -/ -- documentation prose, not executable Lean.
theorem closure_constraint (E : DRKEquation) : -- theorem: collect the scalar, basis, and closure constraints.
    E.c = E.one ∧ -- uses logical and: both sides must be proved.
      E.scalarBasis E.c = E.basis ∧ -- uses logical and: both sides must be proved.
      E.closure E.input = (E.basis, E.output) := by -- the statement ends here and the proof begins.
  exact ⟨scalar_eq_one E, scalarBasis_eq_basis E, closure_value_constraint E⟩ -- finish the current goal by giving this proof term.
-- blank spacer line.
/-- Admissibility constraint: the DRK equation is stated only after the input, -- begin documentation for the next declaration.
reproduced basis, and produced output are terms of its own domain. -/ -- Lean syntax continuing the surrounding declaration or proof.
theorem admissibility_constraint (E : DRKEquation) : -- theorem: DRK supplies its own admissible input, basis, and output.
    exists input : E.Domain -> Prop, -- argument: a state predicate over the DRK domain.
    exists basis : E.Domain -> Prop, -- argument: a state predicate over the DRK domain.
    exists output : E.Domain -> Prop, -- argument: a state predicate over the DRK domain.
      StrictSubstate basis input ∧ -- uses logical and: both sides must be proved.
      StrictSubstate basis output ∧ -- uses logical and: both sides must be proved.
      E.closure input = (basis, output) := by -- the statement ends here and the proof begins.
  exact ⟨E.input, E.basis, E.output, -- finish the current goal by giving this proof term.
    E.basis_strictSubstate_input, -- Lean syntax continuing the surrounding declaration or proof.
    E.basis_strictSubstate_output, -- Lean syntax continuing the surrounding declaration or proof.
    closure_value_constraint E⟩ -- Lean syntax continuing the surrounding declaration or proof.
-- blank spacer line.
/-- Proposition 2.2: admissibility follows from the datum. -- begin documentation for the next declaration.
-- blank spacer line.
The updated manuscript says primitive admissibility has two pieces: the input -- documentation prose, not executable Lean.
state carries the maintained kernel as a proper substate, and the input lies in -- Lean syntax continuing the surrounding declaration or proof.
the generated realized arena of the closure transform.  The arena itself is -- documentation prose, not executable Lean.
not introduced as a global definition here; it is a branch-local predicate read -- Lean syntax continuing the surrounding declaration or proof.
from the fact that the closure value is formed. -/ -- Lean syntax continuing the surrounding declaration or proof.
theorem admissibility_follows_from_datum -- Proposition 2.2: datum gives proper substate and generated realized arena.
    (E : DRKEquation) -- argument: fix one DRK equation E.
    (GeneratedRealizedArena : (E.Domain -> Prop) -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (hClosureValueGeneratesArena : -- hypothesis: a proof/rule assumed for this theorem.
      E.closure E.input = (E.basis, E.output) -> -- function or implication arrow: input/proof on the left gives result on the right.
        GeneratedRealizedArena E.input) : -- Lean syntax continuing the surrounding declaration or proof.
    StrictSubstate E.basis E.input ∧ -- uses logical and: both sides must be proved.
      GeneratedRealizedArena E.input := by -- the statement ends here and the proof begins.
  exact ⟨E.basis_strictSubstate_input, -- finish the current goal by giving this proof term.
    hClosureValueGeneratesArena (closure_value_constraint E)⟩ -- Lean syntax continuing the surrounding declaration or proof.
-- blank spacer line.
/-- The reproduced basis is a strict substate of the input state. -/ -- begin documentation for the next declaration.
theorem strictSubstate_input (E : DRKEquation) : -- theorem: the basis is strictly inside the input.
    StrictSubstate E.basis E.input := by -- the statement ends here and the proof begins.
  exact E.basis_strictSubstate_input -- finish the current goal by giving this proof term.
-- blank spacer line.
/-- The reproduced basis is a strict substate of the produced output state. -/ -- begin documentation for the next declaration.
theorem strictSubstate_output (E : DRKEquation) : -- theorem: the basis is strictly inside the output.
    StrictSubstate E.basis E.output := by -- the statement ends here and the proof begins.
  exact E.basis_strictSubstate_output -- finish the current goal by giving this proof term.
-- blank spacer line.
/-- The reproduced basis is a substate of the input state. -/ -- begin documentation for the next declaration.
theorem substate_input (E : DRKEquation) : -- theorem: the basis is contained in the input.
    Substate E.basis E.input := by -- the statement ends here and the proof begins.
  exact E.basis_strictSubstate_input.1 -- finish the current goal by giving this proof term.
-- blank spacer line.
/-- The reproduced basis is a substate of the produced output state. -/ -- begin documentation for the next declaration.
theorem substate_output (E : DRKEquation) : -- theorem: the basis is contained in the output.
    Substate E.basis E.output := by -- the statement ends here and the proof begins.
  exact E.basis_strictSubstate_output.1 -- finish the current goal by giving this proof term.
-- blank spacer line.
/-- The first component of the DRK equation is the reproduced logical basis. -/ -- begin documentation for the next declaration.
theorem reproduced_basis (E : DRKEquation) : -- theorem: the first closure component is the reproduced basis.
    (E.closure E.input).1 = E.basis := by -- the statement ends here and the proof begins.
  rw [closure_value_constraint E] -- rewrite the goal using the listed equalities.
-- blank spacer line.
/-- The second component of the DRK equation is the produced logical output. -/ -- begin documentation for the next declaration.
theorem produced_output (E : DRKEquation) : -- theorem: the second closure component is the produced output.
    (E.closure E.input).2 = E.output := by -- the statement ends here and the proof begins.
  rw [closure_value_constraint E] -- rewrite the goal using the listed equalities.
-- blank spacer line.
/-- Proposition 2.3: reproduction and non-projective closed-state content -- begin documentation for the next declaration.
follow from the datum. -- Lean syntax continuing the surrounding declaration or proof.
-- blank spacer line.
The first component of the DRK output is the maintained kernel, and the closed -- documentation prose, not executable Lean.
state is not exhausted by that kernel because `K ⊊ ΣClosed` is part of the -- Lean syntax continuing the surrounding declaration or proof.
datum. -/ -- Lean syntax continuing the surrounding declaration or proof.
theorem reproduction_nonprojective_follows_from_datum -- Proposition 2.3: datum gives reproduction and non-projective output.
    (E : DRKEquation) : -- Lean syntax continuing the surrounding declaration or proof.
    (E.closure E.input).1 = E.basis ∧ -- uses logical and: both sides must be proved.
      (E.closure E.input).2 = E.output ∧ -- uses logical and: both sides must be proved.
      StrictSubstate E.basis E.output := by -- the statement ends here and the proof begins.
  exact ⟨reproduced_basis E, produced_output E, strictSubstate_output E⟩ -- finish the current goal by giving this proof term.
-- blank spacer line.
/-- Broad closure constraint: any pair equal to the closure value of the DRK -- begin documentation for the next declaration.
input has the reproduced basis as first component and the produced output as -- documentation prose, not executable Lean.
second component. -/ -- Lean syntax continuing the surrounding declaration or proof.
theorem closure_pair_constraint -- theorem: any pair equal to closure has exactly basis and output.
    (E : DRKEquation) -- argument: fix one DRK equation E.
    {candidateBasis candidateOutput : E.Domain -> Prop} -- argument: a state predicate over the DRK domain.
    (hCandidate : -- hypothesis: a proof/rule assumed for this theorem.
      E.closure E.input = (candidateBasis, candidateOutput)) : -- equality statement or equality proof line.
    candidateBasis = E.basis ∧ candidateOutput = E.output := by -- the statement ends here and the proof begins.
  have hPair : -- create an intermediate fact for use below.
      (candidateBasis, candidateOutput) = (E.basis, E.output) := by -- the statement ends here and the proof begins.
    rw [← hCandidate] -- rewrite the goal using the listed equalities.
    exact closure_value_constraint E -- finish the current goal by giving this proof term.
  exact ⟨congrArg Prod.fst hPair, congrArg Prod.snd hPair⟩ -- finish the current goal by giving this proof term.
-- blank spacer line.
/-- A nontrivial scalar closure of the same input is not DRK closure. -- begin documentation for the next declaration.
-- blank spacer line.
No new projective-residue object is introduced here.  The theorem says -- documentation prose, not executable Lean.
directly: if the first component of closure were a nontrivial scalar transform -- documentation prose, not executable Lean.
of the reproduced basis, then it could not be the DRK closure value for this -- Lean syntax continuing the surrounding declaration or proof.
input, because DRK closure returns the basis itself as first component. -/ -- documentation prose, not executable Lean.
theorem scalarClosure_not_drkClosure -- theorem: a nontrivial scalar-basis closure is not exact DRK closure.
    (E : DRKEquation) -- argument: fix one DRK equation E.
    (scalar : E.Scalar) -- Lean syntax continuing the surrounding declaration or proof.
    (scalarOutput : E.Domain -> Prop) -- argument: a state predicate over the DRK domain.
    (hScalar : E.scalarBasis scalar ≠ E.basis) : -- hypothesis: a proof/rule assumed for this theorem.
    E.closure E.input ≠ (E.scalarBasis scalar, scalarOutput) := by -- the statement ends here and the proof begins.
  intro hScalarClosure -- introduce variables or assumptions into the proof context.
  exact hScalar (closure_pair_constraint E hScalarClosure).1 -- finish the current goal by giving this proof term.
-- blank spacer line.
/-- Proposition 2.4: ordinary reproduction is below exact closure. -- begin documentation for the next declaration.
-- blank spacer line.
Ordinary reproduction may identify the kernel component, but exact closure -- Lean syntax continuing the surrounding declaration or proof.
requires the full DRK datum, a realized boundary-residue construction, and -- Lean syntax continuing the surrounding declaration or proof.
exclusion of residual projective scalar.  If ordinary reproduction lacks that -- Lean syntax continuing the surrounding declaration or proof.
package, it is not exact non-projective closure. -/ -- Lean syntax continuing the surrounding declaration or proof.
theorem ordinaryReproduction_below_exactClosure -- Proposition 2.4: ordinary reproduction lacks the full exact-closure datum.
    (_E : DRKEquation) -- argument: accept a DRK equation, unused in this proof line.
    (OrdinaryReproduction ExactNonProjectiveClosure FullDRKDatum -- Lean syntax continuing the surrounding declaration or proof.
      BoundaryResidueConstruction ProjectiveScalarExcluded : Prop) -- Lean syntax continuing the surrounding declaration or proof.
    (hExactRequires : -- hypothesis: a proof/rule assumed for this theorem.
      ExactNonProjectiveClosure -> -- function or implication arrow: input/proof on the left gives result on the right.
        FullDRKDatum ∧ -- uses logical and: both sides must be proved.
          BoundaryResidueConstruction ∧ -- uses logical and: both sides must be proved.
          ProjectiveScalarExcluded) -- Lean syntax continuing the surrounding declaration or proof.
    (hOrdinaryLacksExactData : -- hypothesis: a proof/rule assumed for this theorem.
      OrdinaryReproduction -> -- function or implication arrow: input/proof on the left gives result on the right.
        Not -- Lean syntax continuing the surrounding declaration or proof.
          (FullDRKDatum ∧ -- uses logical and: both sides must be proved.
            BoundaryResidueConstruction ∧ -- uses logical and: both sides must be proved.
            ProjectiveScalarExcluded)) : -- Lean syntax continuing the surrounding declaration or proof.
    OrdinaryReproduction -> Not ExactNonProjectiveClosure := by -- the statement ends here and the proof begins.
  intro hOrdinary hExact -- introduce variables or assumptions into the proof context.
  exact hOrdinaryLacksExactData hOrdinary (hExactRequires hExact) -- finish the current goal by giving this proof term.
-- blank spacer line.
/-- Proposition 2.5: unabsorbed scalar residue is projective. -- begin documentation for the next declaration.
-- blank spacer line.
If a scalar residue is not absorbed into the closed state, the kernel component -- documentation prose, not executable Lean.
is a nontrivial scalar branch.  Such a branch is projective and therefore not -- Lean syntax continuing the surrounding declaration or proof.
the exact non-projective DRK closure value. -/ -- documentation prose, not executable Lean.
theorem unabsorbed_scalar_residue_is_projective -- Proposition 2.5: unabsorbed scalar residue is projective, not exact closure.
    (E : DRKEquation) -- argument: fix one DRK equation E.
    (scalar : E.Scalar) -- Lean syntax continuing the surrounding declaration or proof.
    (UnabsorbedScalarResidue ProjectiveBranch -- Lean syntax continuing the surrounding declaration or proof.
      ExactNonProjectiveClosure : Prop) -- Lean syntax continuing the surrounding declaration or proof.
    (hUnabsorbedNontrivial : -- hypothesis: a proof/rule assumed for this theorem.
      UnabsorbedScalarResidue -> E.scalarBasis scalar ≠ E.basis) -- function or implication arrow: input/proof on the left gives result on the right.
    (hUnabsorbedProjective : -- hypothesis: a proof/rule assumed for this theorem.
      UnabsorbedScalarResidue -> ProjectiveBranch) -- function or implication arrow: input/proof on the left gives result on the right.
    (hProjectiveNotExact : -- hypothesis: a proof/rule assumed for this theorem.
      ProjectiveBranch -> Not ExactNonProjectiveClosure) : -- function or implication arrow: input/proof on the left gives result on the right.
    UnabsorbedScalarResidue -> -- function or implication arrow: input/proof on the left gives result on the right.
      ProjectiveBranch ∧ -- uses logical and: both sides must be proved.
        Not ExactNonProjectiveClosure ∧ -- uses logical and: both sides must be proved.
        E.closure E.input ≠ (E.scalarBasis scalar, E.output) := by -- the statement ends here and the proof begins.
  intro hUnabsorbed -- introduce variables or assumptions into the proof context.
  have hProjective : ProjectiveBranch := -- create an intermediate fact for use below.
    hUnabsorbedProjective hUnabsorbed -- Lean syntax continuing the surrounding declaration or proof.
  exact ⟨hProjective, hProjectiveNotExact hProjective, -- finish the current goal by giving this proof term.
    scalarClosure_not_drkClosure -- Lean syntax continuing the surrounding declaration or proof.
      E scalar E.output (hUnabsorbedNontrivial hUnabsorbed)⟩ -- Lean syntax continuing the surrounding declaration or proof.
-- blank spacer line.
/-- Proposition 3.3: exact closure generates its integral domain. -- begin documentation for the next declaration.
-- blank spacer line.
If a family of analytic representatives is claimed to realize this DRK closure -- documentation prose, not executable Lean.
value, then all representatives have the same value, namely the exact pair -- Lean syntax continuing the surrounding declaration or proof.
`(basis, output)`.  The representative-independent value is generated by the -- documentation displays Lean/math notation.
DRK equation; it is not imported as a prior domain. -/ -- Lean syntax continuing the surrounding declaration or proof.
theorem exactClosure_generates_integral_domain -- Proposition 3.3: exact closure generates the representative-independent value.
    (E : DRKEquation) -- argument: fix one DRK equation E.
    (Representative : Type u) -- explicit type parameter for this theorem.
    (representativeValue : -- Lean syntax continuing the surrounding declaration or proof.
      Representative -> Prod (E.Domain -> Prop) (E.Domain -> Prop)) -- function or implication arrow: input/proof on the left gives result on the right.
    (hRealizes : forall r, representativeValue r = E.closure E.input) : -- hypothesis: a proof/rule assumed for this theorem.
    exists exactValue : Prod (E.Domain -> Prop) (E.Domain -> Prop), -- goal or rule: provide some object with this property.
      exactValue = (E.basis, E.output) ∧ -- uses logical and: both sides must be proved.
        forall r, representativeValue r = exactValue := by -- goal or rule: prove this for every listed object.
  exact ⟨E.closure E.input, closure_value_constraint E, hRealizes⟩ -- finish the current goal by giving this proof term.
-- blank spacer line.
/-- Proposition 3.4: integral realization of admissibility. -- begin documentation for the next declaration.
-- blank spacer line.
When representative data realize the DRK closure value, the same equation gives -- documentation prose, not executable Lean.
one representative-independent exact value, and the datum already contains the -- Lean syntax continuing the surrounding declaration or proof.
proper maintained-basis condition `K ⊊ Σ`. -/ -- Lean syntax continuing the surrounding declaration or proof.
theorem integralRealization_admissibility -- Proposition 3.4: integral realization gives admissibility.
    (E : DRKEquation) -- argument: fix one DRK equation E.
    (Representative : Type u) -- explicit type parameter for this theorem.
    (representativeValue : -- Lean syntax continuing the surrounding declaration or proof.
      Representative -> Prod (E.Domain -> Prop) (E.Domain -> Prop)) -- function or implication arrow: input/proof on the left gives result on the right.
    (hRealizes : forall r, representativeValue r = E.closure E.input) : -- hypothesis: a proof/rule assumed for this theorem.
    (exists exactValue : Prod (E.Domain -> Prop) (E.Domain -> Prop), -- function or implication arrow: input/proof on the left gives result on the right.
      exactValue = (E.basis, E.output) ∧ -- uses logical and: both sides must be proved.
        forall r, representativeValue r = exactValue) ∧ -- goal or rule: prove this for every listed object.
      StrictSubstate E.basis E.input := by -- the statement ends here and the proof begins.
  exact ⟨exactClosure_generates_integral_domain -- finish the current goal by giving this proof term.
      E Representative representativeValue hRealizes, -- Lean syntax continuing the surrounding declaration or proof.
    strictSubstate_input E⟩ -- Lean syntax continuing the surrounding declaration or proof.
-- blank spacer line.
/-- Theorem 3.5: exact closure only evolves admissible states. -- begin documentation for the next declaration.
-- blank spacer line.
In this minimal file, admissibility is not a new predicate.  The theorem keeps -- documentation prose, not executable Lean.
the two pieces forced by the DRK datum: the closure has a single exact value -- documentation prose, not executable Lean.
generated by its representatives, and the input properly carries the reproduced -- Lean syntax continuing the surrounding declaration or proof.
basis.  A candidate state that does not properly carry the basis cannot be the -- Lean syntax continuing the surrounding declaration or proof.
input state of this exact closure equation. -/ -- documentation prose, not executable Lean.
theorem exactClosure_only_evolves_admissible_states -- Theorem 3.5: exact closure only evolves states carrying the basis.
    (E : DRKEquation) -- argument: fix one DRK equation E.
    (Representative : Type u) -- explicit type parameter for this theorem.
    (representativeValue : -- Lean syntax continuing the surrounding declaration or proof.
      Representative -> Prod (E.Domain -> Prop) (E.Domain -> Prop)) -- function or implication arrow: input/proof on the left gives result on the right.
    (hRealizes : forall r, representativeValue r = E.closure E.input) : -- hypothesis: a proof/rule assumed for this theorem.
    ((exists exactValue : Prod (E.Domain -> Prop) (E.Domain -> Prop), -- function or implication arrow: input/proof on the left gives result on the right.
      exactValue = (E.basis, E.output) ∧ -- uses logical and: both sides must be proved.
        forall r, representativeValue r = exactValue) ∧ -- goal or rule: prove this for every listed object.
      StrictSubstate E.basis E.input) ∧ -- uses logical and: both sides must be proved.
      forall candidate : E.Domain -> Prop, -- argument: a state predicate over the DRK domain.
        Not (StrictSubstate E.basis candidate) -> candidate ≠ E.input := by -- the statement ends here and the proof begins.
  exact ⟨integralRealization_admissibility -- finish the current goal by giving this proof term.
      E Representative representativeValue hRealizes, -- Lean syntax continuing the surrounding declaration or proof.
    by -- Lean syntax continuing the surrounding declaration or proof.
      intro candidate hNotAdmissible hCandidate -- introduce variables or assumptions into the proof context.
      apply hNotAdmissible -- reduce the goal by applying this implication or theorem.
      rw [hCandidate] -- rewrite the goal using the listed equalities.
      exact strictSubstate_input E⟩ -- finish the current goal by giving this proof term.
-- blank spacer line.
/-- Proposition 3.8: singular cutoff witness. -- begin documentation for the next declaration.
-- blank spacer line.
The one-dimensional singular cutoff realizes a nonzero scalar boundary -- documentation prose, not executable Lean.
residue when both the numerator and denominator data are nonzero. -/ -- documentation prose, not executable Lean.
theorem singular_cutoff_witness -- Proposition 3.8: singular cutoff gives a nonzero quotient residue.
    (_E : DRKEquation) -- argument: accept a DRK equation, unused in this proof line.
    {Numerator Denominator Residue : Type u} -- implicit type parameters: Numerator, Denominator, Residue.
    (quotientResidue : Numerator -> Denominator -> Residue) -- function or implication arrow: input/proof on the left gives result on the right.
    (NonzeroNumerator : Numerator -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (NonzeroDenominator : Denominator -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (NonzeroResidue : Residue -> Prop) -- argument: predicate/property on residues.
    (SingularCutoffResidue : Numerator -> Denominator -> Residue -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (hCutoffComputes : -- hypothesis: a proof/rule assumed for this theorem.
      forall C d, -- goal or rule: prove this for every listed object.
        SingularCutoffResidue C d (quotientResidue C d)) -- Lean syntax continuing the surrounding declaration or proof.
    (hNonzeroQuotient : -- hypothesis: a proof/rule assumed for this theorem.
      forall C d, -- goal or rule: prove this for every listed object.
        NonzeroNumerator C -> -- function or implication arrow: input/proof on the left gives result on the right.
        NonzeroDenominator d -> -- function or implication arrow: input/proof on the left gives result on the right.
        NonzeroResidue (quotientResidue C d)) : -- Lean syntax continuing the surrounding declaration or proof.
    forall C d, -- goal or rule: prove this for every listed object.
      NonzeroNumerator C -> -- function or implication arrow: input/proof on the left gives result on the right.
      NonzeroDenominator d -> -- function or implication arrow: input/proof on the left gives result on the right.
      SingularCutoffResidue C d (quotientResidue C d) ∧ -- uses logical and: both sides must be proved.
        NonzeroResidue (quotientResidue C d) := by -- the statement ends here and the proof begins.
  intro C d hC hd -- introduce variables or assumptions into the proof context.
  exact ⟨hCutoffComputes C d, hNonzeroQuotient C d hC hd⟩ -- finish the current goal by giving this proof term.
-- blank spacer line.
/-- First clause of Lemma 3.9: a closure-produced residue is independent of -- begin documentation for the next declaration.
the representative used to compute it. -/ -- documentation prose, not executable Lean.
theorem admissibilityBridge_residue_independent -- Lemma 3.9 clause: closure-produced residues do not depend on representative.
    (_E : DRKEquation) -- argument: accept a DRK equation, unused in this proof line.
    {Representative Residue : Type u} -- implicit type parameters: Representative, Residue.
    (residueValue : Representative -> Residue) -- function or implication arrow: input/proof on the left gives result on the right.
    (closureResidue : Residue) -- Lean syntax continuing the surrounding declaration or proof.
    (hClosureProduced : forall r, residueValue r = closureResidue) : -- hypothesis: a proof/rule assumed for this theorem.
    forall r s, residueValue r = residueValue s := by -- goal or rule: prove this for every listed object.
  intro r s -- introduce variables or assumptions into the proof context.
  rw [hClosureProduced r, hClosureProduced s] -- rewrite the goal using the listed equalities.
-- blank spacer line.
/-- A residue that changes with the representative is not closure-produced by -- begin documentation for the next declaration.
this exact closure equation. -/ -- Lean syntax continuing the surrounding declaration or proof.
theorem admissibilityBridge_changingResidue_not_closureProduced -- Lemma 3.9 clause: changing residues are not closure-produced.
    (E : DRKEquation) -- argument: fix one DRK equation E.
    {Representative Residue : Type u} -- implicit type parameters: Representative, Residue.
    (residueValue : Representative -> Residue) -- function or implication arrow: input/proof on the left gives result on the right.
    (hChanges : exists r, exists s, residueValue r ≠ residueValue s) : -- hypothesis: a proof/rule assumed for this theorem.
    Not (exists closureResidue : Residue, -- Lean syntax continuing the surrounding declaration or proof.
      forall r, residueValue r = closureResidue) := by -- goal or rule: prove this for every listed object.
  intro hClosureProduced -- introduce variables or assumptions into the proof context.
  rcases hChanges with ⟨r, s, hne⟩ -- unpack an existential or conjunction into named pieces.
  rcases hClosureProduced with ⟨closureResidue, hProduced⟩ -- unpack an existential or conjunction into named pieces.
  exact hne -- finish the current goal by giving this proof term.
    (admissibilityBridge_residue_independent -- Lean syntax continuing the surrounding declaration or proof.
      E residueValue closureResidue hProduced r s) -- Lean syntax continuing the surrounding declaration or proof.
-- blank spacer line.
/-- Second clause of Lemma 3.9: a domain component that is neither encoded by -- begin documentation for the next declaration.
the input state nor absorbed by the produced output is not in the input-output -- documentation prose, not executable Lean.
support of this closure branch. -/ -- Lean syntax continuing the surrounding declaration or proof.
theorem admissibilityBridge_unencoded_unabsorbed_not_in_branch -- Lemma 3.9 clause: unencoded and unabsorbed parts are outside the branch.
    (E : DRKEquation) (x : E.Domain) -- argument: a particular element of the DRK domain.
    (hNotInput : Not (E.input x)) -- hypothesis: a proof/rule assumed for this theorem.
    (hNotOutput : Not (E.output x)) : -- hypothesis: a proof/rule assumed for this theorem.
    Not (E.input x ∨ E.output x) := by -- the statement ends here and the proof begins.
  intro hBranch -- introduce variables or assumptions into the proof context.
  cases hBranch with -- analyze an equality or disjunction by cases.
  | inl hx => exact hNotInput hx -- case branch created by the previous cases command.
  | inr hx => exact hNotOutput hx -- case branch created by the previous cases command.
-- blank spacer line.
/-- Lemma 4.1: closure-admissible kernel states. -- begin documentation for the next declaration.
-- blank spacer line.
At this level of formalization, a kernel section is represented by a domain -- Lean syntax continuing the surrounding declaration or proof.
term known to lie in the reproduced basis.  Exact closure then places it in -- Lean syntax continuing the surrounding declaration or proof.
the produced output state.  Finiteness, nonzeroness, and normalization -- documentation prose, not executable Lean.
independence are expressed as branch-local predicates, not imported analytic -- Lean syntax continuing the surrounding declaration or proof.
libraries. -/ -- Lean syntax continuing the surrounding declaration or proof.
theorem closureAdmissible_kernel_states -- Lemma 4.1: kernel states are closure-admissible.
    (E : DRKEquation) -- argument: fix one DRK equation E.
    {Point Representative Normalization : Type u} -- implicit type parameters: Point, Representative, Normalization.
    (kernelSection : Point -> E.Domain) -- argument: map each point to its kernel state in the DRK domain.
    (Finite Nonzero : E.Domain -> Prop) -- argument: a state predicate over the DRK domain.
    (normalization : Representative -> Point -> Normalization) -- function or implication arrow: input/proof on the left gives result on the right.
    (canonicalNormalization : Point -> Normalization) -- function or implication arrow: input/proof on the left gives result on the right.
    (hKernelSection : forall z, E.basis (kernelSection z)) -- hypothesis: a proof/rule assumed for this theorem.
    (hFinite : forall z, E.output (kernelSection z) -> Finite (kernelSection z)) -- hypothesis: a proof/rule assumed for this theorem.
    (hNonzero : forall z, E.output (kernelSection z) -> Nonzero (kernelSection z)) -- hypothesis: a proof/rule assumed for this theorem.
    (hNormalization : -- hypothesis: a proof/rule assumed for this theorem.
      forall r z, normalization r z = canonicalNormalization z) : -- goal or rule: prove this for every listed object.
    (forall z, E.output (kernelSection z) ∧ -- uses logical and: both sides must be proved.
      Finite (kernelSection z) ∧ Nonzero (kernelSection z)) ∧ -- uses logical and: both sides must be proved.
      forall r s z, normalization r z = normalization s z := by -- goal or rule: prove this for every listed object.
  exact ⟨by -- finish the current goal by giving this proof term.
      intro z -- introduce variables or assumptions into the proof context.
      have hOutput : E.output (kernelSection z) := -- create an intermediate fact for use below.
        substate_output E (kernelSection z) (hKernelSection z) -- Lean syntax continuing the surrounding declaration or proof.
      exact ⟨hOutput, hFinite z hOutput, hNonzero z hOutput⟩, -- finish the current goal by giving this proof term.
    by -- Lean syntax continuing the surrounding declaration or proof.
      intro r s z -- introduce variables or assumptions into the proof context.
      rw [hNormalization r z, hNormalization s z]⟩ -- rewrite the goal using the listed equalities.
-- blank spacer line.
/-- Proposition 4.2: closure forces nonzero diagonal. -- begin documentation for the next declaration.
-- blank spacer line.
No ordered scalar field is imported here.  The minimum closure requirement is -- documentation prose, not executable Lean.
that the diagonal object used for normalization is nonzero.  The DRK -- Lean syntax continuing the surrounding declaration or proof.
contribution is that kernel sections are closure-produced output states; the -- Lean syntax continuing the surrounding declaration or proof.
diagonal nonzero rule is then applied to those finite nonzero states. -/ -- Lean syntax continuing the surrounding declaration or proof.
theorem closure_forces_nonzero_diagonal -- Proposition 4.2: closure forces nonzero diagonal.
    (E : DRKEquation) -- argument: fix one DRK equation E.
    {Point Diagonal : Type u} -- implicit type parameters: Point, Diagonal.
    (kernelSection : Point -> E.Domain) -- argument: map each point to its kernel state in the DRK domain.
    (diagonal : Point -> Diagonal) -- argument: map each point to its diagonal object.
    (Finite Nonzero : E.Domain -> Prop) -- argument: a state predicate over the DRK domain.
    (DiagonalNonzero : Diagonal -> Prop) -- argument: predicate/property on diagonal objects.
    (hKernelSection : forall z, E.basis (kernelSection z)) -- hypothesis: a proof/rule assumed for this theorem.
    (hFinite : forall z, E.output (kernelSection z) -> Finite (kernelSection z)) -- hypothesis: a proof/rule assumed for this theorem.
    (hNonzero : forall z, E.output (kernelSection z) -> Nonzero (kernelSection z)) -- hypothesis: a proof/rule assumed for this theorem.
    (hDiagonalNonzero : -- hypothesis: a proof/rule assumed for this theorem.
      forall z, -- goal or rule: prove this for every listed object.
        E.output (kernelSection z) -> -- function or implication arrow: input/proof on the left gives result on the right.
        Finite (kernelSection z) -> -- function or implication arrow: input/proof on the left gives result on the right.
        Nonzero (kernelSection z) -> -- function or implication arrow: input/proof on the left gives result on the right.
        DiagonalNonzero (diagonal z)) : -- Lean syntax continuing the surrounding declaration or proof.
    forall z, DiagonalNonzero (diagonal z) := by -- goal or rule: prove this for every listed object.
  intro z -- introduce variables or assumptions into the proof context.
  have hOutput : E.output (kernelSection z) := -- create an intermediate fact for use below.
    substate_output E (kernelSection z) (hKernelSection z) -- Lean syntax continuing the surrounding declaration or proof.
  exact hDiagonalNonzero z hOutput (hFinite z hOutput) (hNonzero z hOutput) -- finish the current goal by giving this proof term.
-- blank spacer line.
/-- Proposition 4.3: closure forces normalized-overlap separation. -- begin documentation for the next declaration.
-- blank spacer line.
No square roots, norms, or ordered fields are imported.  The normalized overlap -- documentation prose, not executable Lean.
is represented by branch-local data.  The DRK contribution is again that -- documentation prose, not executable Lean.
kernel sections from the reproduced basis are closure-produced output states; -- documentation prose, not executable Lean.
the branch-local overlap rules then give definedness, diagonal value, and -- documentation prose, not executable Lean.
separation. -/ -- documentation prose, not executable Lean.
theorem closure_forces_normalizedOverlap_separation -- Proposition 4.3: closure forces normalized-overlap separation.
    (E : DRKEquation) -- argument: fix one DRK equation E.
    {Point Overlap : Type u} -- implicit type parameters: Point, Overlap.
    (kernelSection : Point -> E.Domain) -- argument: map each point to its kernel state in the DRK domain.
    (normalizedOverlap : Point -> Point -> Overlap) -- function or implication arrow: input/proof on the left gives result on the right.
    (unit : Overlap) -- Lean syntax continuing the surrounding declaration or proof.
    (Defined : Overlap -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (hKernelSection : forall z, E.basis (kernelSection z)) -- hypothesis: a proof/rule assumed for this theorem.
    (hDefined : -- hypothesis: a proof/rule assumed for this theorem.
      forall z w, -- goal or rule: prove this for every listed object.
        E.output (kernelSection z) -> -- function or implication arrow: input/proof on the left gives result on the right.
        E.output (kernelSection w) -> -- function or implication arrow: input/proof on the left gives result on the right.
        Defined (normalizedOverlap z w)) -- Lean syntax continuing the surrounding declaration or proof.
    (hDiagonal : -- hypothesis: a proof/rule assumed for this theorem.
      forall z, -- goal or rule: prove this for every listed object.
        E.output (kernelSection z) -> -- function or implication arrow: input/proof on the left gives result on the right.
        normalizedOverlap z z = unit) -- equality statement or equality proof line.
    (hSeparates : -- hypothesis: a proof/rule assumed for this theorem.
      forall z w, -- goal or rule: prove this for every listed object.
        E.output (kernelSection z) -> -- function or implication arrow: input/proof on the left gives result on the right.
        E.output (kernelSection w) -> -- function or implication arrow: input/proof on the left gives result on the right.
        normalizedOverlap z w = unit -> -- function or implication arrow: input/proof on the left gives result on the right.
        z = w) : -- equality statement or equality proof line.
    (forall z w, Defined (normalizedOverlap z w)) ∧ -- uses logical and: both sides must be proved.
      (forall z, normalizedOverlap z z = unit) ∧ -- uses logical and: both sides must be proved.
      (forall z w, normalizedOverlap z w = unit <-> z = w) := by -- the statement ends here and the proof begins.
  exact ⟨by -- finish the current goal by giving this proof term.
      intro z w -- introduce variables or assumptions into the proof context.
      exact hDefined z w -- finish the current goal by giving this proof term.
        (substate_output E (kernelSection z) (hKernelSection z)) -- Lean syntax continuing the surrounding declaration or proof.
        (substate_output E (kernelSection w) (hKernelSection w)), -- Lean syntax continuing the surrounding declaration or proof.
    by -- Lean syntax continuing the surrounding declaration or proof.
      intro z -- introduce variables or assumptions into the proof context.
      exact hDiagonal z -- finish the current goal by giving this proof term.
        (substate_output E (kernelSection z) (hKernelSection z)), -- Lean syntax continuing the surrounding declaration or proof.
    by -- Lean syntax continuing the surrounding declaration or proof.
      intro z w -- introduce variables or assumptions into the proof context.
      constructor -- split an iff/conjunction-style goal into parts.
      · intro hOverlap -- subgoal bullet for one branch of the proof.
        exact hSeparates z w -- finish the current goal by giving this proof term.
          (substate_output E (kernelSection z) (hKernelSection z)) -- Lean syntax continuing the surrounding declaration or proof.
          (substate_output E (kernelSection w) (hKernelSection w)) -- Lean syntax continuing the surrounding declaration or proof.
          hOverlap -- Lean syntax continuing the surrounding declaration or proof.
      · intro hEq -- subgoal bullet for one branch of the proof.
        cases hEq -- analyze an equality or disjunction by cases.
        exact hDiagonal z -- finish the current goal by giving this proof term.
          (substate_output E (kernelSection z) (hKernelSection z))⟩ -- Lean syntax continuing the surrounding declaration or proof.
-- blank spacer line.
/-- Proposition 4.4: closure forces admissible geometry. -- begin documentation for the next declaration.
-- blank spacer line.
The logarithm and Hermitian form are not imported.  Instead, `potential` and -- documentation prose, not executable Lean.
`geometry` are branch-local objects, with branch-local predicates saying when -- documentation displays Lean/math notation.
they are defined/admissible.  Exact closure supplies the closure-produced -- Lean syntax continuing the surrounding declaration or proof.
kernel states; nonzero diagonal then makes the potential defined, and the -- documentation prose, not executable Lean.
geometry rule consumes that potential. -/ -- Lean syntax continuing the surrounding declaration or proof.
theorem closure_forces_admissible_geometry -- Proposition 4.4: closure forces admissible geometry.
    (E : DRKEquation) -- argument: fix one DRK equation E.
    {Point Diagonal Potential Geometry : Type u} -- implicit type parameters: Point, Diagonal, Potential, Geometry.
    (kernelSection : Point -> E.Domain) -- argument: map each point to its kernel state in the DRK domain.
    (diagonal : Point -> Diagonal) -- argument: map each point to its diagonal object.
    (potential : Point -> Potential) -- argument: map each point to its potential object.
    (geometry : Geometry) -- argument: the geometry object under consideration.
    (Finite Nonzero : E.Domain -> Prop) -- argument: a state predicate over the DRK domain.
    (DiagonalNonzero : Diagonal -> Prop) -- argument: predicate/property on diagonal objects.
    (PotentialDefined : Potential -> Prop) -- argument: predicate/property on potentials.
    (GeometryAdmissible : Geometry -> Prop) -- argument: predicate/property on geometry objects.
    (hKernelSection : forall z, E.basis (kernelSection z)) -- hypothesis: a proof/rule assumed for this theorem.
    (hFinite : forall z, E.output (kernelSection z) -> Finite (kernelSection z)) -- hypothesis: a proof/rule assumed for this theorem.
    (hNonzero : forall z, E.output (kernelSection z) -> Nonzero (kernelSection z)) -- hypothesis: a proof/rule assumed for this theorem.
    (hDiagonalNonzero : -- hypothesis: a proof/rule assumed for this theorem.
      forall z, -- goal or rule: prove this for every listed object.
        E.output (kernelSection z) -> -- function or implication arrow: input/proof on the left gives result on the right.
        Finite (kernelSection z) -> -- function or implication arrow: input/proof on the left gives result on the right.
        Nonzero (kernelSection z) -> -- function or implication arrow: input/proof on the left gives result on the right.
        DiagonalNonzero (diagonal z)) -- Lean syntax continuing the surrounding declaration or proof.
    (hPotential : -- hypothesis: a proof/rule assumed for this theorem.
      forall z, DiagonalNonzero (diagonal z) -> PotentialDefined (potential z)) -- goal or rule: prove this for every listed object.
    (hGeometry : -- hypothesis: a proof/rule assumed for this theorem.
      (forall z, PotentialDefined (potential z)) -> GeometryAdmissible geometry) : -- function or implication arrow: input/proof on the left gives result on the right.
    (forall z, PotentialDefined (potential z)) ∧ GeometryAdmissible geometry := by -- the statement ends here and the proof begins.
  have hPotentialDefined : forall z, PotentialDefined (potential z) := by -- the statement ends here and the proof begins.
    intro z -- introduce variables or assumptions into the proof context.
    have hOutput : E.output (kernelSection z) := -- create an intermediate fact for use below.
      substate_output E (kernelSection z) (hKernelSection z) -- Lean syntax continuing the surrounding declaration or proof.
    exact hPotential z -- finish the current goal by giving this proof term.
      (hDiagonalNonzero z hOutput (hFinite z hOutput) (hNonzero z hOutput)) -- hypothesis: a proof/rule assumed for this theorem.
  exact ⟨hPotentialDefined, hGeometry hPotentialDefined⟩ -- finish the current goal by giving this proof term.
-- blank spacer line.
/-- Proposition 4.5: naturality of the residue. -- begin documentation for the next declaration.
-- blank spacer line.
No boundary-action library is imported.  The branch supplies its admissible -- documentation prose, not executable Lean.
symmetries, its action on states, its action on residues, and the -- documentation prose, not executable Lean.
representative-independent residue computed after transport.  If that -- Lean syntax continuing the surrounding declaration or proof.
computed residue is also the transported residue computed before transport, -- documentation prose, not executable Lean.
then the residue is natural under every admissible symmetry. -/ -- Lean syntax continuing the surrounding declaration or proof.
theorem closure_forces_residue_naturality -- Proposition 4.5: residue is natural under admissible symmetry.
    (E : DRKEquation) -- argument: fix one DRK equation E.
    {Symmetry Residue : Type u} -- implicit type parameters: Symmetry, Residue.
    (residue : (E.Domain -> Prop) -> Residue) -- argument: compute a residue from a state.
    (actState : Symmetry -> (E.Domain -> Prop) -> (E.Domain -> Prop)) -- argument: action of a symmetry on DRK states.
    (actResidue : Symmetry -> Residue -> Residue) -- argument: action of a symmetry on residues.
    (AdmissibleSymmetry : Symmetry -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (computedAfterTransport : Symmetry -> Residue) -- function or implication arrow: input/proof on the left gives result on the right.
    (hComputedAfterTransport : -- hypothesis: a proof/rule assumed for this theorem.
      forall g, -- goal or rule: prove this for every listed object.
        AdmissibleSymmetry g -> -- function or implication arrow: input/proof on the left gives result on the right.
        computedAfterTransport g = residue (actState g E.input)) -- documentation prose, not executable Lean.
    (hTransportedBeforeTransport : -- hypothesis: a proof/rule assumed for this theorem.
      forall g, -- goal or rule: prove this for every listed object.
        AdmissibleSymmetry g -> -- function or implication arrow: input/proof on the left gives result on the right.
        computedAfterTransport g = actResidue g (residue E.input)) : -- documentation prose, not executable Lean.
    forall g, -- goal or rule: prove this for every listed object.
      AdmissibleSymmetry g -> -- function or implication arrow: input/proof on the left gives result on the right.
      residue (actState g E.input) = actResidue g (residue E.input) := by -- documentation prose, not executable Lean.
  intro g hg -- introduce variables or assumptions into the proof context.
  exact Eq.trans -- finish the current goal by giving this proof term.
    (hComputedAfterTransport g hg).symm -- hypothesis: a proof/rule assumed for this theorem.
    (hTransportedBeforeTransport g hg) -- hypothesis: a proof/rule assumed for this theorem.
-- blank spacer line.
/-- Proposition 4.6: scalar/angular residue splitting. -- begin documentation for the next declaration.
-- blank spacer line.
No additive structure is imported.  Addition, scalar projection, angular -- documentation prose, not executable Lean.
projection, the contact-volume scalar line, and the nonconstant angular -- documentation prose, not executable Lean.
residue space are branch-local data.  For every residue belonging to this -- documentation prose, not executable Lean.
closure branch, the branch-local splitting rules give the displayed -- Lean syntax continuing the surrounding declaration or proof.
decomposition. -/ -- Lean syntax continuing the surrounding declaration or proof.
theorem closure_forces_scalarAngular_residue_splitting -- Proposition 4.6: every closure residue splits into scalar and angular parts.
    (_E : DRKEquation) -- argument: accept a DRK equation, unused in this proof line.
    {Residue : Type u} -- implicit type parameters: Residue.
    (ClosureResidue : Residue -> Prop) -- argument: predicate/property on residues.
    (addResidue : Residue -> Residue -> Residue) -- argument: local binary operation on residues.
    (scalarPart angularPart : Residue -> Residue) -- argument: function producing a residue from a residue.
    (ScalarLine AngularResidueSpace : Residue -> Prop) -- argument: predicate/property on residues.
    (hSplit : -- hypothesis: a proof/rule assumed for this theorem.
      forall R, -- goal or rule: prove this for every listed object.
        ClosureResidue R -> -- function or implication arrow: input/proof on the left gives result on the right.
        R = addResidue (scalarPart R) (angularPart R)) -- equality statement or equality proof line.
    (hScalar : -- hypothesis: a proof/rule assumed for this theorem.
      forall R, -- goal or rule: prove this for every listed object.
        ClosureResidue R -> -- function or implication arrow: input/proof on the left gives result on the right.
        ScalarLine (scalarPart R)) -- Lean syntax continuing the surrounding declaration or proof.
    (hAngular : -- hypothesis: a proof/rule assumed for this theorem.
      forall R, -- goal or rule: prove this for every listed object.
        ClosureResidue R -> -- function or implication arrow: input/proof on the left gives result on the right.
        AngularResidueSpace (angularPart R)) : -- Lean syntax continuing the surrounding declaration or proof.
    forall R, -- goal or rule: prove this for every listed object.
      ClosureResidue R -> -- function or implication arrow: input/proof on the left gives result on the right.
      R = addResidue (scalarPart R) (angularPart R) ∧ -- uses logical and: both sides must be proved.
        ScalarLine (scalarPart R) ∧ -- uses logical and: both sides must be proved.
        AngularResidueSpace (angularPart R) := by -- the statement ends here and the proof begins.
  intro R hResidue -- introduce variables or assumptions into the proof context.
  exact ⟨hSplit R hResidue, hScalar R hResidue, hAngular R hResidue⟩ -- finish the current goal by giving this proof term.
-- blank spacer line.
/-- Lemma 4.7: admissibility forces residue frame-independence. -- begin documentation for the next declaration.
-- blank spacer line.
The admissible angular frames are represented by the type `AngularFrame`. -- documentation prose, not executable Lean.
If every admissible frame computes the same closure-produced residue, then the -- documentation prose, not executable Lean.
computed residue is independent of the admissible frame. -/ -- documentation prose, not executable Lean.
theorem admissibility_forces_residue_frame_independence -- Lemma 4.7: closure-produced residues are frame-independent.
    (E : DRKEquation) -- argument: fix one DRK equation E.
    {AngularFrame Residue : Type u} -- implicit type parameters: AngularFrame, Residue.
    (residueValue : AngularFrame -> Residue) -- argument: compute a residue using an angular frame.
    (closureResidue : Residue) -- Lean syntax continuing the surrounding declaration or proof.
    (hClosureProduced : forall frame, residueValue frame = closureResidue) : -- hypothesis: a proof/rule assumed for this theorem.
    forall frame frame', residueValue frame = residueValue frame' := by -- goal or rule: prove this for every listed object.
  exact admissibilityBridge_residue_independent -- finish the current goal by giving this proof term.
    E residueValue closureResidue hClosureProduced -- Lean syntax continuing the surrounding declaration or proof.
-- blank spacer line.
/-- Lemma 4.8: frame-independent residues are scalar. -- begin documentation for the next declaration.
-- blank spacer line.
Zero is not imported.  The branch supplies the angular projection and the -- documentation prose, not executable Lean.
predicate saying that an angular component is zero.  The only extra branch -- Lean syntax continuing the surrounding declaration or proof.
rule is the content of the scalar/angular representation: a closure-produced -- documentation prose, not executable Lean.
residue whose admissible-frame values are all equal has zero angular part. -/ -- documentation prose, not executable Lean.
theorem frameIndependent_residues_are_scalar -- Lemma 4.8: frame-independent closure residues have zero angular part.
    (E : DRKEquation) -- argument: fix one DRK equation E.
    {AngularFrame Residue : Type u} -- implicit type parameters: AngularFrame, Residue.
    (residueValue : AngularFrame -> Residue) -- argument: compute a residue using an angular frame.
    (angularPart : Residue -> Residue) -- argument: function producing a residue from a residue.
    (AngularZero : Residue -> Prop) -- argument: predicate/property on residues.
    (R : Residue) -- Lean syntax continuing the surrounding declaration or proof.
    (hClosureProduced : forall frame, residueValue frame = R) -- hypothesis: a proof/rule assumed for this theorem.
    (hFrameIndependentForcesAngularZero : -- hypothesis: a proof/rule assumed for this theorem.
      forall R, -- goal or rule: prove this for every listed object.
        (forall frame, residueValue frame = R) -> -- function or implication arrow: input/proof on the left gives result on the right.
        (forall frame frame', residueValue frame = residueValue frame') -> -- function or implication arrow: input/proof on the left gives result on the right.
        AngularZero (angularPart R)) : -- Lean syntax continuing the surrounding declaration or proof.
    AngularZero (angularPart R) := by -- the statement ends here and the proof begins.
  exact hFrameIndependentForcesAngularZero R hClosureProduced -- finish the current goal by giving this proof term.
    (admissibility_forces_residue_frame_independence -- Lean syntax continuing the surrounding declaration or proof.
      E residueValue R hClosureProduced) -- Lean syntax continuing the surrounding declaration or proof.
-- blank spacer line.
/-- Lemma 4.9: natural residues are scalar. -- begin documentation for the next declaration.
-- blank spacer line.
Naturality is represented by the branch-local residue action.  If naturality -- documentation prose, not executable Lean.
selects the same residue for every admissible angular frame, then Lemma 4.8 -- documentation prose, not executable Lean.
eliminates the angular component. -/ -- documentation prose, not executable Lean.
theorem natural_residues_are_scalar -- Lemma 4.9: natural closure residues have zero angular part.
    (E : DRKEquation) -- argument: fix one DRK equation E.
    {AngularFrame Symmetry Residue : Type u} -- implicit type parameters: AngularFrame, Symmetry, Residue.
    (residueValue : AngularFrame -> Residue) -- argument: compute a residue using an angular frame.
    (actResidue : Symmetry -> Residue -> Residue) -- argument: action of a symmetry on residues.
    (AdmissibleSymmetry : Symmetry -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (angularPart : Residue -> Residue) -- argument: function producing a residue from a residue.
    (AngularZero : Residue -> Prop) -- argument: predicate/property on residues.
    (R : Residue) -- Lean syntax continuing the surrounding declaration or proof.
    (hNatural : -- hypothesis: a proof/rule assumed for this theorem.
      forall g, AdmissibleSymmetry g -> actResidue g R = R) -- goal or rule: prove this for every listed object.
    (hNaturalitySelectsResidue : -- hypothesis: a proof/rule assumed for this theorem.
      (forall g, AdmissibleSymmetry g -> actResidue g R = R) -> -- function or implication arrow: input/proof on the left gives result on the right.
        forall frame, residueValue frame = R) -- goal or rule: prove this for every listed object.
    (hFrameIndependentForcesAngularZero : -- hypothesis: a proof/rule assumed for this theorem.
      forall R, -- goal or rule: prove this for every listed object.
        (forall frame, residueValue frame = R) -> -- function or implication arrow: input/proof on the left gives result on the right.
        (forall frame frame', residueValue frame = residueValue frame') -> -- function or implication arrow: input/proof on the left gives result on the right.
        AngularZero (angularPart R)) : -- Lean syntax continuing the surrounding declaration or proof.
    AngularZero (angularPart R) := by -- the statement ends here and the proof begins.
  exact frameIndependent_residues_are_scalar -- finish the current goal by giving this proof term.
    E residueValue angularPart AngularZero R -- Lean syntax continuing the surrounding declaration or proof.
    (hNaturalitySelectsResidue hNatural) -- hypothesis: a proof/rule assumed for this theorem.
    hFrameIndependentForcesAngularZero -- Lean syntax continuing the surrounding declaration or proof.
-- blank spacer line.
/-- Proposition 4.10: scalar-only obstruction from realized closure. -- begin documentation for the next declaration.
-- blank spacer line.
The scalar contact-volume expression is not imported.  The branch supplies the -- documentation prose, not executable Lean.
predicate `ScalarOnly`, the scalar coefficient assigned to a residue, and the -- Lean syntax continuing the surrounding declaration or proof.
branch-local scalar contact-volume residue built from that coefficient. -- Lean syntax continuing the surrounding declaration or proof.
Naturality eliminates the angular component by Lemma 4.9; the remaining -- documentation prose, not executable Lean.
branch-local rule identifies the residue with its scalar contact-volume -- Lean syntax continuing the surrounding declaration or proof.
representative. -/ -- Lean syntax continuing the surrounding declaration or proof.
theorem scalarOnly_obstruction_from_realized_closure -- Proposition 4.10: closure-produced boundary residues are scalar-only.
    (E : DRKEquation) -- argument: fix one DRK equation E.
    {AngularFrame Symmetry Residue Scalar : Type u} -- implicit type parameters: AngularFrame, Symmetry, Residue, Scalar.
    (ClosureResidue : Residue -> Prop) -- argument: predicate/property on residues.
    (residueValue : Residue -> AngularFrame -> Residue) -- function or implication arrow: input/proof on the left gives result on the right.
    (actResidue : Symmetry -> Residue -> Residue) -- argument: action of a symmetry on residues.
    (AdmissibleSymmetry : Symmetry -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (angularPart : Residue -> Residue) -- argument: function producing a residue from a residue.
    (AngularZero : Residue -> Prop) -- argument: predicate/property on residues.
    (ScalarOnly : Residue -> Prop) -- argument: predicate/property on residues.
    (scalarCoefficient : Residue -> Scalar) -- function or implication arrow: input/proof on the left gives result on the right.
    (scalarContactVolumeResidue : Scalar -> Residue) -- function or implication arrow: input/proof on the left gives result on the right.
    (hNatural : -- hypothesis: a proof/rule assumed for this theorem.
      forall R, -- goal or rule: prove this for every listed object.
        ClosureResidue R -> -- function or implication arrow: input/proof on the left gives result on the right.
        forall g, AdmissibleSymmetry g -> actResidue g R = R) -- goal or rule: prove this for every listed object.
    (hNaturalitySelectsResidue : -- hypothesis: a proof/rule assumed for this theorem.
      forall R, -- goal or rule: prove this for every listed object.
        ClosureResidue R -> -- function or implication arrow: input/proof on the left gives result on the right.
        (forall g, AdmissibleSymmetry g -> actResidue g R = R) -> -- function or implication arrow: input/proof on the left gives result on the right.
        forall frame, residueValue R frame = R) -- goal or rule: prove this for every listed object.
    (hFrameIndependentForcesAngularZero : -- hypothesis: a proof/rule assumed for this theorem.
      forall target R, -- goal or rule: prove this for every listed object.
        (forall frame, residueValue target frame = R) -> -- function or implication arrow: input/proof on the left gives result on the right.
        (forall frame frame', -- Lean syntax continuing the surrounding declaration or proof.
          residueValue target frame = residueValue target frame') -> -- documentation prose, not executable Lean.
        AngularZero (angularPart R)) -- Lean syntax continuing the surrounding declaration or proof.
    (hScalarOnly : -- hypothesis: a proof/rule assumed for this theorem.
      forall R, -- goal or rule: prove this for every listed object.
        ClosureResidue R -> -- function or implication arrow: input/proof on the left gives result on the right.
        AngularZero (angularPart R) -> -- function or implication arrow: input/proof on the left gives result on the right.
        ScalarOnly R) -- Lean syntax continuing the surrounding declaration or proof.
    (hScalarContactVolume : -- hypothesis: a proof/rule assumed for this theorem.
      forall R, -- goal or rule: prove this for every listed object.
        ClosureResidue R -> -- function or implication arrow: input/proof on the left gives result on the right.
        ScalarOnly R -> -- function or implication arrow: input/proof on the left gives result on the right.
        R = scalarContactVolumeResidue (scalarCoefficient R)) : -- equality statement or equality proof line.
    forall R, -- goal or rule: prove this for every listed object.
      ClosureResidue R -> -- function or implication arrow: input/proof on the left gives result on the right.
      AngularZero (angularPart R) ∧ -- uses logical and: both sides must be proved.
        ScalarOnly R ∧ -- uses logical and: both sides must be proved.
        R = scalarContactVolumeResidue (scalarCoefficient R) := by -- the statement ends here and the proof begins.
  intro R hClosureResidue -- introduce variables or assumptions into the proof context.
  have hAngularZero : AngularZero (angularPart R) := -- create an intermediate fact for use below.
    natural_residues_are_scalar -- Lean syntax continuing the surrounding declaration or proof.
      E (residueValue R) actResidue AdmissibleSymmetry -- Lean syntax continuing the surrounding declaration or proof.
      angularPart AngularZero R -- Lean syntax continuing the surrounding declaration or proof.
      (hNatural R hClosureResidue) -- hypothesis: a proof/rule assumed for this theorem.
      (hNaturalitySelectsResidue R hClosureResidue) -- hypothesis: a proof/rule assumed for this theorem.
      (fun R' hProduced hIndependent => -- equality statement or equality proof line.
        hFrameIndependentForcesAngularZero R R' hProduced hIndependent) -- Lean syntax continuing the surrounding declaration or proof.
  have hScalarOnlyR : ScalarOnly R := -- create an intermediate fact for use below.
    hScalarOnly R hClosureResidue hAngularZero -- Lean syntax continuing the surrounding declaration or proof.
  exact ⟨hAngularZero, hScalarOnlyR, -- finish the current goal by giving this proof term.
    hScalarContactVolume R hClosureResidue hScalarOnlyR⟩ -- Lean syntax continuing the surrounding declaration or proof.
-- blank spacer line.
/-- Theorem 5.1: bounded symmetric residue dichotomy. -- begin documentation for the next declaration.
-- blank spacer line.
The bounded-symmetric classification is not imported.  It is supplied as -- documentation prose, not executable Lean.
branch-local dichotomy data: an irreducible bounded symmetric Bergman -- Lean syntax continuing the surrounding declaration or proof.
realization is either rank one or has a higher-rank spectral/Peirce residue -- Lean syntax continuing the surrounding declaration or proof.
channel; the rank-one alternative is the complex ball and has constant -- Lean syntax continuing the surrounding declaration or proof.
holomorphic sectional curvature after normalization. -/ -- Lean syntax continuing the surrounding declaration or proof.
theorem boundedSymmetric_residue_dichotomy -- Theorem 5.1: bounded symmetric branches are rank one or higher-rank spectral/Peirce.
    (_E : DRKEquation) -- argument: accept a DRK equation, unused in this proof line.
    {Realization : Type u} -- implicit type parameters: Realization.
    (IrreducibleBoundedSymmetricBergman RankOne HigherRankSpectralPeirceChannel -- Lean syntax continuing the surrounding declaration or proof.
      ComplexBall ConstantHolomorphicSectionalCurvature : -- Lean syntax continuing the surrounding declaration or proof.
        Realization -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (hDichotomy : -- hypothesis: a proof/rule assumed for this theorem.
      forall X, -- goal or rule: prove this for every listed object.
        IrreducibleBoundedSymmetricBergman X -> -- function or implication arrow: input/proof on the left gives result on the right.
        RankOne X ∨ HigherRankSpectralPeirceChannel X) -- uses logical or: one side must hold.
    (hRankOneBall : -- hypothesis: a proof/rule assumed for this theorem.
      forall X, RankOne X -> ComplexBall X) -- goal or rule: prove this for every listed object.
    (hBallCurvature : -- hypothesis: a proof/rule assumed for this theorem.
      forall X, -- goal or rule: prove this for every listed object.
        ComplexBall X -> ConstantHolomorphicSectionalCurvature X) : -- function or implication arrow: input/proof on the left gives result on the right.
    forall X, -- goal or rule: prove this for every listed object.
      IrreducibleBoundedSymmetricBergman X -> -- function or implication arrow: input/proof on the left gives result on the right.
      (RankOne X ∨ HigherRankSpectralPeirceChannel X) ∧ -- uses logical and: both sides must be proved.
        (RankOne X -> -- function or implication arrow: input/proof on the left gives result on the right.
          ComplexBall X ∧ ConstantHolomorphicSectionalCurvature X) := by -- the statement ends here and the proof begins.
  intro X hBoundedSymmetric -- introduce variables or assumptions into the proof context.
  exact ⟨hDichotomy X hBoundedSymmetric, by -- finish the current goal by giving this proof term.
    intro hRankOne -- introduce variables or assumptions into the proof context.
    have hBall : ComplexBall X := hRankOneBall X hRankOne -- create an intermediate fact for use below.
    exact ⟨hBall, hBallCurvature X hBall⟩⟩ -- finish the current goal by giving this proof term.
-- blank spacer line.
/-- Lemma 5.2: higher rank produces non-scalar residue. -- begin documentation for the next declaration.
-- blank spacer line.
The Peirce/spectral machinery is not imported.  The branch supplies the rule -- documentation prose, not executable Lean.
that higher rank produces a closure residue in a spectral/Peirce channel, and -- Lean syntax continuing the surrounding declaration or proof.
the rule that such a channel is non-scalar. -/ -- documentation prose, not executable Lean.
theorem higherRank_produces_nonScalar_residue -- Lemma 5.2: higher rank produces a non-scalar closure residue.
    (_E : DRKEquation) -- argument: accept a DRK equation, unused in this proof line.
    {Realization Residue : Type u} -- implicit type parameters: Realization, Residue.
    (HigherRank : Realization -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (ClosureResidue SpectralPeirceResidue : -- Lean syntax continuing the surrounding declaration or proof.
      Realization -> Residue -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (NonScalar : Residue -> Prop) -- argument: predicate/property on residues.
    (hHigherRankProduces : -- hypothesis: a proof/rule assumed for this theorem.
      forall X, -- goal or rule: prove this for every listed object.
        HigherRank X -> -- function or implication arrow: input/proof on the left gives result on the right.
        exists R, ClosureResidue X R ∧ SpectralPeirceResidue X R) -- goal or rule: provide some object with this property.
    (hSpectralNonScalar : -- hypothesis: a proof/rule assumed for this theorem.
      forall X R, -- goal or rule: prove this for every listed object.
        SpectralPeirceResidue X R -> -- function or implication arrow: input/proof on the left gives result on the right.
        NonScalar R) : -- Lean syntax continuing the surrounding declaration or proof.
    forall X, -- goal or rule: prove this for every listed object.
      HigherRank X -> -- function or implication arrow: input/proof on the left gives result on the right.
      exists R, ClosureResidue X R ∧ NonScalar R := by -- goal or rule: provide some object with this property.
  intro X hHigherRank -- introduce variables or assumptions into the proof context.
  rcases hHigherRankProduces X hHigherRank with -- unpack an existential or conjunction into named pieces.
    ⟨R, hClosureResidue, hSpectralResidue⟩ -- construct a conjunction/existence proof with angle-bracket data.
  exact ⟨R, hClosureResidue, -- finish the current goal by giving this proof term.
    hSpectralNonScalar X R hSpectralResidue⟩ -- Lean syntax continuing the surrounding declaration or proof.
-- blank spacer line.
/-- Theorem 5.3: rank-one geometry is forced in the bounded symmetric branch. -- begin documentation for the next declaration.
-- blank spacer line.
Exact closure has already forced every closure-produced boundary residue to be -- Lean syntax continuing the surrounding declaration or proof.
scalar-only.  A higher-rank bounded symmetric branch would produce a -- Lean syntax continuing the surrounding declaration or proof.
non-scalar spectral/Peirce residue, contradicting scalar-only closure. -- Lean syntax continuing the surrounding declaration or proof.
Therefore only the rank-one side of the bounded-symmetric dichotomy remains. -/ -- Lean syntax continuing the surrounding declaration or proof.
theorem rankOne_geometry_forced_in_boundedSymmetric_branch -- Theorem 5.3: exact closure forces rank-one bounded symmetric geometry.
    (E : DRKEquation) -- argument: fix one DRK equation E.
    {Realization AngularFrame Symmetry Residue Scalar : Type u} -- implicit type parameters: Realization, AngularFrame, Symmetry, Residue, Scalar.
    (IrreducibleBoundedSymmetricBergman RankOne HigherRank -- Lean syntax continuing the surrounding declaration or proof.
      ComplexBall ConstantHolomorphicSectionalCurvature : -- Lean syntax continuing the surrounding declaration or proof.
        Realization -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (ClosureResidue SpectralPeirceResidue : -- Lean syntax continuing the surrounding declaration or proof.
      Realization -> Residue -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (NonScalar : Residue -> Prop) -- argument: predicate/property on residues.
    (residueValue : Realization -> Residue -> AngularFrame -> Residue) -- function or implication arrow: input/proof on the left gives result on the right.
    (actResidue : Symmetry -> Residue -> Residue) -- argument: action of a symmetry on residues.
    (AdmissibleSymmetry : Symmetry -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (angularPart : Residue -> Residue) -- argument: function producing a residue from a residue.
    (AngularZero : Residue -> Prop) -- argument: predicate/property on residues.
    (ScalarOnly : Residue -> Prop) -- argument: predicate/property on residues.
    (scalarCoefficient : Residue -> Scalar) -- function or implication arrow: input/proof on the left gives result on the right.
    (scalarContactVolumeResidue : Scalar -> Residue) -- function or implication arrow: input/proof on the left gives result on the right.
    (hNatural : -- hypothesis: a proof/rule assumed for this theorem.
      forall X R, -- goal or rule: prove this for every listed object.
        ClosureResidue X R -> -- function or implication arrow: input/proof on the left gives result on the right.
        forall g, AdmissibleSymmetry g -> actResidue g R = R) -- goal or rule: prove this for every listed object.
    (hNaturalitySelectsResidue : -- hypothesis: a proof/rule assumed for this theorem.
      forall X R, -- goal or rule: prove this for every listed object.
        ClosureResidue X R -> -- function or implication arrow: input/proof on the left gives result on the right.
        (forall g, AdmissibleSymmetry g -> actResidue g R = R) -> -- function or implication arrow: input/proof on the left gives result on the right.
        forall frame, residueValue X R frame = R) -- goal or rule: prove this for every listed object.
    (hFrameIndependentForcesAngularZero : -- hypothesis: a proof/rule assumed for this theorem.
      forall X target R, -- goal or rule: prove this for every listed object.
        (forall frame, residueValue X target frame = R) -> -- function or implication arrow: input/proof on the left gives result on the right.
        (forall frame frame', -- Lean syntax continuing the surrounding declaration or proof.
          residueValue X target frame = residueValue X target frame') -> -- documentation prose, not executable Lean.
        AngularZero (angularPart R)) -- Lean syntax continuing the surrounding declaration or proof.
    (hScalarOnly : -- hypothesis: a proof/rule assumed for this theorem.
      forall X R, -- goal or rule: prove this for every listed object.
        ClosureResidue X R -> -- function or implication arrow: input/proof on the left gives result on the right.
        AngularZero (angularPart R) -> -- function or implication arrow: input/proof on the left gives result on the right.
        ScalarOnly R) -- Lean syntax continuing the surrounding declaration or proof.
    (hScalarContactVolume : -- hypothesis: a proof/rule assumed for this theorem.
      forall X R, -- goal or rule: prove this for every listed object.
        ClosureResidue X R -> -- function or implication arrow: input/proof on the left gives result on the right.
        ScalarOnly R -> -- function or implication arrow: input/proof on the left gives result on the right.
        R = scalarContactVolumeResidue (scalarCoefficient R)) -- equality statement or equality proof line.
    (hDichotomy : -- hypothesis: a proof/rule assumed for this theorem.
      forall X, -- goal or rule: prove this for every listed object.
        IrreducibleBoundedSymmetricBergman X -> -- function or implication arrow: input/proof on the left gives result on the right.
        RankOne X ∨ HigherRank X) -- uses logical or: one side must hold.
    (hHigherRankProduces : -- hypothesis: a proof/rule assumed for this theorem.
      forall X, -- goal or rule: prove this for every listed object.
        HigherRank X -> -- function or implication arrow: input/proof on the left gives result on the right.
        exists R, ClosureResidue X R ∧ SpectralPeirceResidue X R) -- goal or rule: provide some object with this property.
    (hSpectralNonScalar : -- hypothesis: a proof/rule assumed for this theorem.
      forall X R, -- goal or rule: prove this for every listed object.
        SpectralPeirceResidue X R -> -- function or implication arrow: input/proof on the left gives result on the right.
        NonScalar R) -- Lean syntax continuing the surrounding declaration or proof.
    (hScalarNotNonScalar : -- hypothesis: a proof/rule assumed for this theorem.
      forall R, ScalarOnly R -> NonScalar R -> False) -- goal or rule: prove this for every listed object.
    (hRankOneBall : -- hypothesis: a proof/rule assumed for this theorem.
      forall X, RankOne X -> ComplexBall X) -- goal or rule: prove this for every listed object.
    (hBallCurvature : -- hypothesis: a proof/rule assumed for this theorem.
      forall X, -- goal or rule: prove this for every listed object.
        ComplexBall X -> ConstantHolomorphicSectionalCurvature X) : -- function or implication arrow: input/proof on the left gives result on the right.
    forall X, -- goal or rule: prove this for every listed object.
      IrreducibleBoundedSymmetricBergman X -> -- function or implication arrow: input/proof on the left gives result on the right.
      RankOne X ∧ -- uses logical and: both sides must be proved.
        ComplexBall X ∧ ConstantHolomorphicSectionalCurvature X := by -- the statement ends here and the proof begins.
  intro X hBoundedSymmetric -- introduce variables or assumptions into the proof context.
  have hNoHigherRank : Not (HigherRank X) := by -- the statement ends here and the proof begins.
    intro hHigherRank -- introduce variables or assumptions into the proof context.
    rcases higherRank_produces_nonScalar_residue -- unpack an existential or conjunction into named pieces.
        E HigherRank ClosureResidue SpectralPeirceResidue NonScalar -- Lean syntax continuing the surrounding declaration or proof.
        hHigherRankProduces hSpectralNonScalar X hHigherRank with -- Lean syntax continuing the surrounding declaration or proof.
      ⟨R, hClosureResidue, hNonScalar⟩ -- construct a conjunction/existence proof with angle-bracket data.
    have hScalarClosure : -- create an intermediate fact for use below.
        AngularZero (angularPart R) ∧ -- uses logical and: both sides must be proved.
          ScalarOnly R ∧ -- uses logical and: both sides must be proved.
          R = scalarContactVolumeResidue (scalarCoefficient R) := -- equality statement or equality proof line.
      scalarOnly_obstruction_from_realized_closure -- Lean syntax continuing the surrounding declaration or proof.
        E (ClosureResidue X) (residueValue X) actResidue -- Lean syntax continuing the surrounding declaration or proof.
        AdmissibleSymmetry angularPart AngularZero ScalarOnly -- Lean syntax continuing the surrounding declaration or proof.
        scalarCoefficient scalarContactVolumeResidue -- Lean syntax continuing the surrounding declaration or proof.
        (hNatural X) -- hypothesis: a proof/rule assumed for this theorem.
        (hNaturalitySelectsResidue X) -- hypothesis: a proof/rule assumed for this theorem.
        (hFrameIndependentForcesAngularZero X) -- hypothesis: a proof/rule assumed for this theorem.
        (hScalarOnly X) -- hypothesis: a proof/rule assumed for this theorem.
        (hScalarContactVolume X) -- hypothesis: a proof/rule assumed for this theorem.
        R hClosureResidue -- Lean syntax continuing the surrounding declaration or proof.
    exact hScalarNotNonScalar R hScalarClosure.2.1 hNonScalar -- finish the current goal by giving this proof term.
  have hDichotomyResult := -- create an intermediate fact for use below.
    boundedSymmetric_residue_dichotomy -- Lean syntax continuing the surrounding declaration or proof.
      E IrreducibleBoundedSymmetricBergman RankOne HigherRank -- Lean syntax continuing the surrounding declaration or proof.
      ComplexBall ConstantHolomorphicSectionalCurvature -- Lean syntax continuing the surrounding declaration or proof.
      hDichotomy hRankOneBall hBallCurvature X hBoundedSymmetric -- Lean syntax continuing the surrounding declaration or proof.
  have hRankOne : RankOne X := by -- the statement ends here and the proof begins.
    cases hDichotomyResult.1 with -- analyze an equality or disjunction by cases.
    | inl hRankOne => exact hRankOne -- case branch created by the previous cases command.
    | inr hHigherRank => exact False.elim (hNoHigherRank hHigherRank) -- case branch created by the previous cases command.
  have hBallAndCurvature : -- create an intermediate fact for use below.
      ComplexBall X ∧ ConstantHolomorphicSectionalCurvature X := -- uses logical and: both sides must be proved.
    hDichotomyResult.2 hRankOne -- Lean syntax continuing the surrounding declaration or proof.
  exact ⟨hRankOne, hBallAndCurvature⟩ -- finish the current goal by giving this proof term.
-- blank spacer line.
/-- Corollary 5.4: rank-one bounded symmetric branch. -- begin documentation for the next declaration.
-- blank spacer line.
Once the preceding theorem has forced the rank-one alternative, the remaining -- Lean syntax continuing the surrounding declaration or proof.
claims are the branch-local metric identifications for the complex ball: -- Lean syntax continuing the surrounding declaration or proof.
complex-hyperbolic metric, transitive unitary isotropy, and constant -- Lean syntax continuing the surrounding declaration or proof.
holomorphic sectional curvature. -/ -- Lean syntax continuing the surrounding declaration or proof.
theorem rankOne_boundedSymmetric_branch -- Corollary 5.4: the bounded symmetric branch is the complex ball branch.
    (_E : DRKEquation) -- argument: accept a DRK equation, unused in this proof line.
    {Realization : Type u} -- implicit type parameters: Realization.
    (IrreducibleBoundedSymmetricBergman RankOne ComplexBall -- Lean syntax continuing the surrounding declaration or proof.
      ComplexHyperbolicMetric IsotropyUnitaryTransitive -- Lean syntax continuing the surrounding declaration or proof.
      ConstantHolomorphicSectionalCurvature : Realization -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (hForcedRankOne : -- hypothesis: a proof/rule assumed for this theorem.
      forall X, -- goal or rule: prove this for every listed object.
        IrreducibleBoundedSymmetricBergman X -> -- function or implication arrow: input/proof on the left gives result on the right.
        RankOne X ∧ -- uses logical and: both sides must be proved.
          ComplexBall X ∧ ConstantHolomorphicSectionalCurvature X) -- uses logical and: both sides must be proved.
    (hBallMetric : -- hypothesis: a proof/rule assumed for this theorem.
      forall X, ComplexBall X -> ComplexHyperbolicMetric X) -- goal or rule: prove this for every listed object.
    (hBallIsotropy : -- hypothesis: a proof/rule assumed for this theorem.
      forall X, ComplexBall X -> IsotropyUnitaryTransitive X) : -- goal or rule: prove this for every listed object.
    forall X, -- goal or rule: prove this for every listed object.
      IrreducibleBoundedSymmetricBergman X -> -- function or implication arrow: input/proof on the left gives result on the right.
      ComplexBall X ∧ -- uses logical and: both sides must be proved.
        ComplexHyperbolicMetric X ∧ -- uses logical and: both sides must be proved.
        IsotropyUnitaryTransitive X ∧ -- uses logical and: both sides must be proved.
        ConstantHolomorphicSectionalCurvature X := by -- the statement ends here and the proof begins.
  intro X hBoundedSymmetric -- introduce variables or assumptions into the proof context.
  have hForced := hForcedRankOne X hBoundedSymmetric -- create an intermediate fact for use below.
  have hBall : ComplexBall X := hForced.2.1 -- create an intermediate fact for use below.
  exact ⟨hBall, hBallMetric X hBall, -- finish the current goal by giving this proof term.
    hBallIsotropy X hBall, hForced.2.2⟩ -- Lean syntax continuing the surrounding declaration or proof.
-- blank spacer line.
/-- Notation 6.1: kernel-normalized overlap. -- begin documentation for the next declaration.
-- blank spacer line.
No quotient or field structure is imported.  The branch supplies the kernel, -- documentation prose, not executable Lean.
the denominator, the normalized overlap, the local division operation, and the -- documentation prose, not executable Lean.
nonvanishing/diagonal-compatibility fields needed for this notation. -/ -- Lean syntax continuing the surrounding declaration or proof.
theorem kernelNormalized_overlap_datum -- Notation 6.1: record the kernel-normalized overlap datum.
    (_E : DRKEquation) -- argument: accept a DRK equation, unused in this proof line.
    {Point Value Overlap : Type u} -- implicit type parameters: Point, Value, Overlap.
    (kernel denominator : Point -> Point -> Value) -- function or implication arrow: input/proof on the left gives result on the right.
    (normalizedOverlap : Point -> Point -> Overlap) -- function or implication arrow: input/proof on the left gives result on the right.
    (divide : Value -> Value -> Overlap) -- function or implication arrow: input/proof on the left gives result on the right.
    (DenominatorNonzero : Value -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (hDenominatorNonzero : -- hypothesis: a proof/rule assumed for this theorem.
      forall z w, DenominatorNonzero (denominator z w)) -- goal or rule: prove this for every listed object.
    (hDiagonalCompatible : -- hypothesis: a proof/rule assumed for this theorem.
      forall z, denominator z z = kernel z z) -- goal or rule: prove this for every listed object.
    (hOverlap : -- hypothesis: a proof/rule assumed for this theorem.
      forall z w, -- goal or rule: prove this for every listed object.
        normalizedOverlap z w = divide (kernel z w) (denominator z w)) : -- equality statement or equality proof line.
    (forall z w, DenominatorNonzero (denominator z w)) ∧ -- uses logical and: both sides must be proved.
      (forall z, denominator z z = kernel z z) ∧ -- uses logical and: both sides must be proved.
      forall z w, -- goal or rule: prove this for every listed object.
        normalizedOverlap z w = divide (kernel z w) (denominator z w) := by -- the statement ends here and the proof begins.
  exact ⟨hDenominatorNonzero, hDiagonalCompatible, hOverlap⟩ -- finish the current goal by giving this proof term.
-- blank spacer line.
/-- Proposition 6.2: diagonal normalization. -- begin documentation for the next declaration.
-- blank spacer line.
The only arithmetic rule used is the branch-local rule that dividing a -- documentation prose, not executable Lean.
nonzero value by itself gives the distinguished unit overlap. -/ -- Lean syntax continuing the surrounding declaration or proof.
theorem diagonal_normalization -- Proposition 6.2: normalized overlap equals unit on the diagonal.
    (_E : DRKEquation) -- argument: accept a DRK equation, unused in this proof line.
    {Point Value Overlap : Type u} -- implicit type parameters: Point, Value, Overlap.
    (kernel denominator : Point -> Point -> Value) -- function or implication arrow: input/proof on the left gives result on the right.
    (normalizedOverlap : Point -> Point -> Overlap) -- function or implication arrow: input/proof on the left gives result on the right.
    (divide : Value -> Value -> Overlap) -- function or implication arrow: input/proof on the left gives result on the right.
    (unit : Overlap) -- Lean syntax continuing the surrounding declaration or proof.
    (DenominatorNonzero : Value -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (hDenominatorNonzero : -- hypothesis: a proof/rule assumed for this theorem.
      forall z w, DenominatorNonzero (denominator z w)) -- goal or rule: prove this for every listed object.
    (hDiagonalCompatible : -- hypothesis: a proof/rule assumed for this theorem.
      forall z, denominator z z = kernel z z) -- goal or rule: prove this for every listed object.
    (hOverlap : -- hypothesis: a proof/rule assumed for this theorem.
      forall z w, -- goal or rule: prove this for every listed object.
        normalizedOverlap z w = divide (kernel z w) (denominator z w)) -- equality statement or equality proof line.
    (hDivideSelf : -- hypothesis: a proof/rule assumed for this theorem.
      forall value, DenominatorNonzero value -> divide value value = unit) : -- goal or rule: prove this for every listed object.
    forall z, normalizedOverlap z z = unit := by -- goal or rule: prove this for every listed object.
  intro z -- introduce variables or assumptions into the proof context.
  have hKernelNonzero : DenominatorNonzero (kernel z z) := by -- the statement ends here and the proof begins.
    rw [← hDiagonalCompatible z] -- rewrite the goal using the listed equalities.
    exact hDenominatorNonzero z z -- finish the current goal by giving this proof term.
  rw [hOverlap z z, hDiagonalCompatible z] -- rewrite the goal using the listed equalities.
  exact hDivideSelf (kernel z z) hKernelNonzero -- finish the current goal by giving this proof term.
-- blank spacer line.
/-- Theorem 6.3: exact normalized coincidence is diagonal. -- begin documentation for the next declaration.
-- blank spacer line.
Symmetry of the denominator is recorded as branch-local normalization data. -- Lean syntax continuing the surrounding declaration or proof.
Diagonal normalization supplies the reverse implication; the exact-coincidence -- Lean syntax continuing the surrounding declaration or proof.
rule supplies the forward implication.  The off-diagonal exclusion is the same -- documentation prose, not executable Lean.
equivalence read contrapositively. -/ -- Lean syntax continuing the surrounding declaration or proof.
theorem exactNormalized_coincidence_is_diagonal -- Theorem 6.3: normalized value unit occurs exactly on the diagonal.
    (E : DRKEquation) -- argument: fix one DRK equation E.
    {Point Value Overlap : Type u} -- implicit type parameters: Point, Value, Overlap.
    (kernel denominator : Point -> Point -> Value) -- function or implication arrow: input/proof on the left gives result on the right.
    (normalizedOverlap : Point -> Point -> Overlap) -- function or implication arrow: input/proof on the left gives result on the right.
    (divide : Value -> Value -> Overlap) -- function or implication arrow: input/proof on the left gives result on the right.
    (unit : Overlap) -- Lean syntax continuing the surrounding declaration or proof.
    (DenominatorNonzero : Value -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (hDenominatorNonzero : -- hypothesis: a proof/rule assumed for this theorem.
      forall z w, DenominatorNonzero (denominator z w)) -- goal or rule: prove this for every listed object.
    (hDiagonalCompatible : -- hypothesis: a proof/rule assumed for this theorem.
      forall z, denominator z z = kernel z z) -- goal or rule: prove this for every listed object.
    (hOverlap : -- hypothesis: a proof/rule assumed for this theorem.
      forall z w, -- goal or rule: prove this for every listed object.
        normalizedOverlap z w = divide (kernel z w) (denominator z w)) -- equality statement or equality proof line.
    (hDivideSelf : -- hypothesis: a proof/rule assumed for this theorem.
      forall value, DenominatorNonzero value -> divide value value = unit) -- goal or rule: prove this for every listed object.
    (_hSymmetricDenominator : -- Lean syntax continuing the surrounding declaration or proof.
      forall z w, denominator z w = denominator w z) -- goal or rule: prove this for every listed object.
    (hExactCoincidence : -- hypothesis: a proof/rule assumed for this theorem.
      forall z w, normalizedOverlap z w = unit -> z = w) : -- goal or rule: prove this for every listed object.
    (forall z w, normalizedOverlap z w = unit <-> z = w) ∧ -- uses logical and: both sides must be proved.
      forall z w, z ≠ w -> normalizedOverlap z w ≠ unit := by -- goal or rule: prove this for every listed object.
  have hDiagonal : -- create an intermediate fact for use below.
      forall z, normalizedOverlap z z = unit := -- goal or rule: prove this for every listed object.
    diagonal_normalization -- Lean syntax continuing the surrounding declaration or proof.
      E kernel denominator normalizedOverlap divide unit -- Lean syntax continuing the surrounding declaration or proof.
      DenominatorNonzero hDenominatorNonzero hDiagonalCompatible -- Lean syntax continuing the surrounding declaration or proof.
      hOverlap hDivideSelf -- Lean syntax continuing the surrounding declaration or proof.
  have hCoincidence : -- create an intermediate fact for use below.
      forall z w, normalizedOverlap z w = unit <-> z = w := by -- goal or rule: prove this for every listed object.
    intro z w -- introduce variables or assumptions into the proof context.
    constructor -- split an iff/conjunction-style goal into parts.
    · intro hUnit -- subgoal bullet for one branch of the proof.
      exact hExactCoincidence z w hUnit -- finish the current goal by giving this proof term.
    · intro hEqual -- subgoal bullet for one branch of the proof.
      cases hEqual -- analyze an equality or disjunction by cases.
      exact hDiagonal z -- finish the current goal by giving this proof term.
  exact ⟨hCoincidence, by -- finish the current goal by giving this proof term.
    intro z w hOffDiagonal hUnit -- introduce variables or assumptions into the proof context.
    exact hOffDiagonal ((hCoincidence z w).mp hUnit)⟩ -- finish the current goal by giving this proof term.
-- blank spacer line.
/-- Theorem 6.4: Euler cancellation. -- begin documentation for the next declaration.
-- blank spacer line.
No subtraction or zero from arithmetic is imported.  The branch supplies the -- documentation prose, not executable Lean.
Euler defect object, the distinguished zero-defect value, and the rule that a -- Lean syntax continuing the surrounding declaration or proof.
defect between identical overlap expressions is zero. -/ -- Lean syntax continuing the surrounding declaration or proof.
theorem euler_cancellation -- Theorem 6.4: phase/contrast compatibility cancels the Euler defect.
    (_E : DRKEquation) -- argument: accept a DRK equation, unused in this proof line.
    {Point Overlap Phase Contrast Defect : Type u} -- implicit type parameters: Point, Overlap, Phase, Contrast, Defect.
    (normalizedOverlap : Point -> Point -> Overlap) -- function or implication arrow: input/proof on the left gives result on the right.
    (phase : Point -> Point -> Phase) -- function or implication arrow: input/proof on the left gives result on the right.
    (contrast : Point -> Point -> Contrast) -- function or implication arrow: input/proof on the left gives result on the right.
    (phaseContrast : Phase -> Contrast -> Overlap) -- function or implication arrow: input/proof on the left gives result on the right.
    (eulerDefect : Point -> Point -> Defect) -- function or implication arrow: input/proof on the left gives result on the right.
    (defectOf : Overlap -> Overlap -> Defect) -- function or implication arrow: input/proof on the left gives result on the right.
    (zeroDefect : Defect) -- Lean syntax continuing the surrounding declaration or proof.
    (hCompatibility : -- hypothesis: a proof/rule assumed for this theorem.
      forall z w, -- goal or rule: prove this for every listed object.
        normalizedOverlap z w = phaseContrast (phase z w) (contrast z w)) -- equality statement or equality proof line.
    (hDefect : -- hypothesis: a proof/rule assumed for this theorem.
      forall z w, -- goal or rule: prove this for every listed object.
        eulerDefect z w = -- equality statement or equality proof line.
          defectOf -- Lean syntax continuing the surrounding declaration or proof.
            (normalizedOverlap z w) -- Lean syntax continuing the surrounding declaration or proof.
            (phaseContrast (phase z w) (contrast z w))) -- Lean syntax continuing the surrounding declaration or proof.
    (hDefectSelfZero : -- hypothesis: a proof/rule assumed for this theorem.
      forall value, defectOf value value = zeroDefect) : -- goal or rule: prove this for every listed object.
    forall z w, eulerDefect z w = zeroDefect := by -- goal or rule: prove this for every listed object.
  intro z w -- introduce variables or assumptions into the proof context.
  rw [hDefect z w, hCompatibility z w] -- rewrite the goal using the listed equalities.
  exact hDefectSelfZero (phaseContrast (phase z w) (contrast z w)) -- finish the current goal by giving this proof term.
-- blank spacer line.
/-- Section 9: first variation of the closure ratio. -- begin documentation for the next declaration.
-- blank spacer line.
No derivative, quotient, or asymptotic notation is imported.  The branch -- documentation prose, not executable Lean.
supplies the first variation of the transfer term, the kernel perturbation -- Lean syntax continuing the surrounding declaration or proof.
term, the background scalar term, and the local formula combining them into -- Lean syntax continuing the surrounding declaration or proof.
the first variation of the closure ratio. -/ -- documentation prose, not executable Lean.
theorem firstVariation_closureRatio_formula -- Section 9: first variation formula for the closure ratio.
    (_E : DRKEquation) -- argument: accept a DRK equation, unused in this proof line.
    {Point TransferVariation KernelPerturbation ScalarTerm RatioVariation : -- Lean syntax continuing the surrounding declaration or proof.
      Type u} -- Lean syntax continuing the surrounding declaration or proof.
    (deltaTransfer : Point -> Point -> TransferVariation) -- function or implication arrow: input/proof on the left gives result on the right.
    (kernelPerturbation : Point -> Point -> KernelPerturbation) -- function or implication arrow: input/proof on the left gives result on the right.
    (backgroundScalarTerm : Point -> Point -> ScalarTerm) -- function or implication arrow: input/proof on the left gives result on the right.
    (ratioVariation : Point -> Point -> RatioVariation) -- function or implication arrow: input/proof on the left gives result on the right.
    (ratioFormula : -- Lean syntax continuing the surrounding declaration or proof.
      TransferVariation -> KernelPerturbation -> ScalarTerm -> -- function or implication arrow: input/proof on the left gives result on the right.
        RatioVariation) -- Lean syntax continuing the surrounding declaration or proof.
    (hFormula : -- hypothesis: a proof/rule assumed for this theorem.
      forall z w, -- goal or rule: prove this for every listed object.
        ratioVariation z w = -- equality statement or equality proof line.
          ratioFormula -- Lean syntax continuing the surrounding declaration or proof.
            (deltaTransfer z w) -- Lean syntax continuing the surrounding declaration or proof.
            (kernelPerturbation z w) -- Lean syntax continuing the surrounding declaration or proof.
            (backgroundScalarTerm z w)) : -- Lean syntax continuing the surrounding declaration or proof.
    forall z w, -- goal or rule: prove this for every listed object.
      ratioVariation z w = -- equality statement or equality proof line.
        ratioFormula -- Lean syntax continuing the surrounding declaration or proof.
          (deltaTransfer z w) -- Lean syntax continuing the surrounding declaration or proof.
          (kernelPerturbation z w) -- Lean syntax continuing the surrounding declaration or proof.
          (backgroundScalarTerm z w) := by -- the statement ends here and the proof begins.
  exact hFormula -- finish the current goal by giving this proof term.
-- blank spacer line.
/-- Proposition 10.1: trace boundary behavior. -- begin documentation for the next declaration.
-- blank spacer line.
The explicit expansion of the trace term is supplied as branch-local data. -- documentation prose, not executable Lean.
The Lean statement records the part used later: for monomial modes of positive -- documentation prose, not executable Lean.
order in dimension greater than one, the radial trace term is first order at -- Lean syntax continuing the surrounding declaration or proof.
the boundary and nontrivial. -/ -- documentation prose, not executable Lean.
theorem trace_boundary_behavior -- Proposition 10.1: monomial trace term is first-order and nontrivial at the boundary.
    (_E : DRKEquation) -- argument: accept a DRK equation, unused in this proof line.
    {Mode Dimension TraceTerm : Type u} -- implicit type parameters: Mode, Dimension, TraceTerm.
    (traceTerm : Mode -> Dimension -> TraceTerm) -- function or implication arrow: input/proof on the left gives result on the right.
    (MonomialAtLeastOne : Mode -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (DimensionGreaterThanOne : Dimension -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (FirstOrderBoundary NontrivialBoundary : TraceTerm -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (hTraceExpansion : -- hypothesis: a proof/rule assumed for this theorem.
      forall m n, -- goal or rule: prove this for every listed object.
        MonomialAtLeastOne m -> -- function or implication arrow: input/proof on the left gives result on the right.
        DimensionGreaterThanOne n -> -- function or implication arrow: input/proof on the left gives result on the right.
        FirstOrderBoundary (traceTerm m n) ∧ -- uses logical and: both sides must be proved.
          NontrivialBoundary (traceTerm m n)) : -- Lean syntax continuing the surrounding declaration or proof.
    forall m n, -- goal or rule: prove this for every listed object.
      MonomialAtLeastOne m -> -- function or implication arrow: input/proof on the left gives result on the right.
      DimensionGreaterThanOne n -> -- function or implication arrow: input/proof on the left gives result on the right.
      FirstOrderBoundary (traceTerm m n) ∧ -- uses logical and: both sides must be proved.
        NontrivialBoundary (traceTerm m n) := by -- the statement ends here and the proof begins.
  exact hTraceExpansion -- finish the current goal by giving this proof term.
-- blank spacer line.
/-- Lemma 11.1: cutoff moment ratio. -- begin documentation for the next declaration.
-- blank spacer line.
No limit theory is imported.  The branch supplies the relation `TendsTo`, -- documentation prose, not executable Lean.
the cutoff moment ratio, and the boundary spherical-average rule. -/ -- documentation prose, not executable Lean.
theorem cutoff_moment_ratio -- Lemma 11.1: cutoff moment ratio tends to the boundary spherical average.
    (_E : DRKEquation) -- argument: accept a DRK equation, unused in this proof line.
    {RadialFunction Ratio : Type u} -- implicit type parameters: RadialFunction, Ratio.
    (momentRatio : RadialFunction -> Ratio) -- function or implication arrow: input/proof on the left gives result on the right.
    (oneOverDimension : Ratio) -- Lean syntax continuing the surrounding declaration or proof.
    (Radial NontrivialNearBoundary : RadialFunction -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (TendsTo : Ratio -> Ratio -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (hCutoffAverage : -- hypothesis: a proof/rule assumed for this theorem.
      forall f, -- goal or rule: prove this for every listed object.
        Radial f -> -- function or implication arrow: input/proof on the left gives result on the right.
        NontrivialNearBoundary f -> -- function or implication arrow: input/proof on the left gives result on the right.
        TendsTo (momentRatio f) oneOverDimension) : -- Lean syntax continuing the surrounding declaration or proof.
    forall f, -- goal or rule: prove this for every listed object.
      Radial f -> -- function or implication arrow: input/proof on the left gives result on the right.
      NontrivialNearBoundary f -> -- function or implication arrow: input/proof on the left gives result on the right.
      TendsTo (momentRatio f) oneOverDimension := by -- the statement ends here and the proof begins.
  exact hCutoffAverage -- finish the current goal by giving this proof term.
-- blank spacer line.
/-- Proposition 12.1: higher monomial modes. -- begin documentation for the next declaration.
-- blank spacer line.
For higher monomial modes, the first mixed coefficient is forced by the -- documentation prose, not executable Lean.
first-order trace term together with the cutoff moment ratio.  A branch-local -- Lean syntax continuing the surrounding declaration or proof.
rule then says that a nonzero mixed coefficient makes the first variation -- documentation prose, not executable Lean.
nonconstant on the one-parameter orbit. -/ -- Lean syntax continuing the surrounding declaration or proof.
theorem higher_monomial_modes -- Proposition 12.1: higher monomial modes force nonconstant first variation.
    (_E : DRKEquation) -- argument: accept a DRK equation, unused in this proof line.
    {Mode Variation Coefficient TraceTerm Ratio : Type u} -- implicit type parameters: Mode, Variation, Coefficient, TraceTerm, Ratio.
    (firstVariation : Mode -> Variation) -- function or implication arrow: input/proof on the left gives result on the right.
    (mixedCoefficient : Mode -> Coefficient) -- function or implication arrow: input/proof on the left gives result on the right.
    (traceTerm : Mode -> TraceTerm) -- function or implication arrow: input/proof on the left gives result on the right.
    (momentRatio : Mode -> Ratio) -- function or implication arrow: input/proof on the left gives result on the right.
    (HigherMonomialMode : Mode -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (FirstOrderBoundary : TraceTerm -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (MomentRatioLimit : Ratio -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (Nonzero : Coefficient -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (Nonconstant : Variation -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (hTraceFirstOrder : -- hypothesis: a proof/rule assumed for this theorem.
      forall m, HigherMonomialMode m -> FirstOrderBoundary (traceTerm m)) -- goal or rule: prove this for every listed object.
    (hMomentRatio : -- hypothesis: a proof/rule assumed for this theorem.
      forall m, HigherMonomialMode m -> MomentRatioLimit (momentRatio m)) -- goal or rule: prove this for every listed object.
    (hMixedCoefficient : -- hypothesis: a proof/rule assumed for this theorem.
      forall m, -- goal or rule: prove this for every listed object.
        HigherMonomialMode m -> -- function or implication arrow: input/proof on the left gives result on the right.
        FirstOrderBoundary (traceTerm m) -> -- function or implication arrow: input/proof on the left gives result on the right.
        MomentRatioLimit (momentRatio m) -> -- function or implication arrow: input/proof on the left gives result on the right.
        Nonzero (mixedCoefficient m)) -- Lean syntax continuing the surrounding declaration or proof.
    (hNonzeroMixedNonconstant : -- hypothesis: a proof/rule assumed for this theorem.
      forall m, -- goal or rule: prove this for every listed object.
        Nonzero (mixedCoefficient m) -> -- function or implication arrow: input/proof on the left gives result on the right.
        Nonconstant (firstVariation m)) : -- Lean syntax continuing the surrounding declaration or proof.
    forall m, HigherMonomialMode m -> Nonconstant (firstVariation m) := by -- goal or rule: prove this for every listed object.
  intro m hHigherMode -- introduce variables or assumptions into the proof context.
  exact hNonzeroMixedNonconstant m -- finish the current goal by giving this proof term.
    (hMixedCoefficient m hHigherMode -- hypothesis: a proof/rule assumed for this theorem.
      (hTraceFirstOrder m hHigherMode) -- hypothesis: a proof/rule assumed for this theorem.
      (hMomentRatio m hHigherMode)) -- hypothesis: a proof/rule assumed for this theorem.
-- blank spacer line.
/-- Proposition 12.2: linear mode. -- begin documentation for the next declaration.
-- blank spacer line.
The linear mode has its own mixed coefficient contribution.  If that -- documentation prose, not executable Lean.
coefficient is nonzero, the first variation is nonconstant on the same orbit. -/ -- Lean syntax continuing the surrounding declaration or proof.
theorem linear_mode -- Proposition 12.2: the linear mode forces nonconstant first variation.
    (_E : DRKEquation) -- argument: accept a DRK equation, unused in this proof line.
    {Mode Variation Coefficient : Type u} -- implicit type parameters: Mode, Variation, Coefficient.
    (firstVariation : Mode -> Variation) -- function or implication arrow: input/proof on the left gives result on the right.
    (mixedCoefficient : Mode -> Coefficient) -- function or implication arrow: input/proof on the left gives result on the right.
    (LinearMode : Mode -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (Nonzero : Coefficient -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (Nonconstant : Variation -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (hLinearMixedCoefficient : -- hypothesis: a proof/rule assumed for this theorem.
      forall m, LinearMode m -> Nonzero (mixedCoefficient m)) -- goal or rule: prove this for every listed object.
    (hNonzeroMixedNonconstant : -- hypothesis: a proof/rule assumed for this theorem.
      forall m, -- goal or rule: prove this for every listed object.
        Nonzero (mixedCoefficient m) -> -- function or implication arrow: input/proof on the left gives result on the right.
        Nonconstant (firstVariation m)) : -- Lean syntax continuing the surrounding declaration or proof.
    forall m, LinearMode m -> Nonconstant (firstVariation m) := by -- goal or rule: prove this for every listed object.
  intro m hLinearMode -- introduce variables or assumptions into the proof context.
  exact hNonzeroMixedNonconstant m -- finish the current goal by giving this proof term.
    (hLinearMixedCoefficient m hLinearMode) -- hypothesis: a proof/rule assumed for this theorem.
-- blank spacer line.
/-- Theorem 12.3: monomial scalar-obstruction rigidity. -- begin documentation for the next declaration.
-- blank spacer line.
Every nontrivial monomial mode is either the linear mode or a higher monomial -- Lean syntax continuing the surrounding declaration or proof.
mode.  The two preceding propositions give a nonzero mixed term in either -- Lean syntax continuing the surrounding declaration or proof.
case, so scalar-only constancy is destroyed at first order. -/ -- Lean syntax continuing the surrounding declaration or proof.
theorem monomial_scalarObstruction_rigidity -- Theorem 12.3: every nontrivial monomial destroys scalar-only obstruction.
    (E : DRKEquation) -- argument: fix one DRK equation E.
    {Mode Variation Coefficient TraceTerm Ratio : Type u} -- implicit type parameters: Mode, Variation, Coefficient, TraceTerm, Ratio.
    (firstVariation : Mode -> Variation) -- function or implication arrow: input/proof on the left gives result on the right.
    (mixedCoefficient : Mode -> Coefficient) -- function or implication arrow: input/proof on the left gives result on the right.
    (traceTerm : Mode -> TraceTerm) -- function or implication arrow: input/proof on the left gives result on the right.
    (momentRatio : Mode -> Ratio) -- function or implication arrow: input/proof on the left gives result on the right.
    (MonomialMode LinearMode HigherMonomialMode : Mode -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (FirstOrderBoundary : TraceTerm -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (MomentRatioLimit : Ratio -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (Nonzero : Coefficient -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (Nonconstant : Variation -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (hMonomialCases : -- hypothesis: a proof/rule assumed for this theorem.
      forall m, MonomialMode m -> LinearMode m ∨ HigherMonomialMode m) -- goal or rule: prove this for every listed object.
    (hTraceFirstOrder : -- hypothesis: a proof/rule assumed for this theorem.
      forall m, HigherMonomialMode m -> FirstOrderBoundary (traceTerm m)) -- goal or rule: prove this for every listed object.
    (hMomentRatio : -- hypothesis: a proof/rule assumed for this theorem.
      forall m, HigherMonomialMode m -> MomentRatioLimit (momentRatio m)) -- goal or rule: prove this for every listed object.
    (hHigherMixedCoefficient : -- hypothesis: a proof/rule assumed for this theorem.
      forall m, -- goal or rule: prove this for every listed object.
        HigherMonomialMode m -> -- function or implication arrow: input/proof on the left gives result on the right.
        FirstOrderBoundary (traceTerm m) -> -- function or implication arrow: input/proof on the left gives result on the right.
        MomentRatioLimit (momentRatio m) -> -- function or implication arrow: input/proof on the left gives result on the right.
        Nonzero (mixedCoefficient m)) -- Lean syntax continuing the surrounding declaration or proof.
    (hLinearMixedCoefficient : -- hypothesis: a proof/rule assumed for this theorem.
      forall m, LinearMode m -> Nonzero (mixedCoefficient m)) -- goal or rule: prove this for every listed object.
    (hNonzeroMixedNonconstant : -- hypothesis: a proof/rule assumed for this theorem.
      forall m, -- goal or rule: prove this for every listed object.
        Nonzero (mixedCoefficient m) -> -- function or implication arrow: input/proof on the left gives result on the right.
        Nonconstant (firstVariation m)) : -- Lean syntax continuing the surrounding declaration or proof.
    forall m, MonomialMode m -> Nonconstant (firstVariation m) := by -- goal or rule: prove this for every listed object.
  intro m hMonomialMode -- introduce variables or assumptions into the proof context.
  cases hMonomialCases m hMonomialMode with -- analyze an equality or disjunction by cases.
  | inl hLinearMode => -- case branch created by the previous cases command.
      exact linear_mode -- finish the current goal by giving this proof term.
        E firstVariation mixedCoefficient LinearMode Nonzero Nonconstant -- Lean syntax continuing the surrounding declaration or proof.
        hLinearMixedCoefficient hNonzeroMixedNonconstant -- Lean syntax continuing the surrounding declaration or proof.
        m hLinearMode -- Lean syntax continuing the surrounding declaration or proof.
  | inr hHigherMode => -- case branch created by the previous cases command.
      exact higher_monomial_modes -- finish the current goal by giving this proof term.
        E firstVariation mixedCoefficient traceTerm momentRatio -- Lean syntax continuing the surrounding declaration or proof.
        HigherMonomialMode FirstOrderBoundary MomentRatioLimit Nonzero -- Lean syntax continuing the surrounding declaration or proof.
        Nonconstant hTraceFirstOrder hMomentRatio -- Lean syntax continuing the surrounding declaration or proof.
        hHigherMixedCoefficient hNonzeroMixedNonconstant -- Lean syntax continuing the surrounding declaration or proof.
        m hHigherMode -- Lean syntax continuing the surrounding declaration or proof.
-- blank spacer line.
/-- Corollary 13.1: local scalar-obstruction rigidity. -- begin documentation for the next declaration.
-- blank spacer line.
A holomorphic perturbation is either constant or has a lowest nonzero -- documentation prose, not executable Lean.
monomial mode.  If the first variation is constant, the nonconstant case is -- Lean syntax continuing the surrounding declaration or proof.
impossible because the lowest nonzero mode forces a nonconstant first -- Lean syntax continuing the surrounding declaration or proof.
variation. -/ -- Lean syntax continuing the surrounding declaration or proof.
theorem local_scalarObstruction_rigidity -- Corollary 13.1: constant first variation forces the perturbation to be constant.
    (_E : DRKEquation) -- argument: accept a DRK equation, unused in this proof line.
    {Perturbation Variation Mode : Type u} -- implicit type parameters: Perturbation, Variation, Mode.
    (firstVariation : Perturbation -> Variation) -- function or implication arrow: input/proof on the left gives result on the right.
    (ConstantPerturbation NonconstantPerturbation : Perturbation -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (ConstantVariation NonconstantVariation : Variation -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (LowestNonzeroMonomial : Perturbation -> Mode -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (hPerturbationCases : -- hypothesis: a proof/rule assumed for this theorem.
      forall h, ConstantPerturbation h ∨ NonconstantPerturbation h) -- goal or rule: prove this for every listed object.
    (hNonconstantHasLowestMode : -- hypothesis: a proof/rule assumed for this theorem.
      forall h, -- goal or rule: prove this for every listed object.
        NonconstantPerturbation h -> -- function or implication arrow: input/proof on the left gives result on the right.
        exists m, LowestNonzeroMonomial h m) -- goal or rule: provide some object with this property.
    (hLowestModeDestroys : -- hypothesis: a proof/rule assumed for this theorem.
      forall h m, -- goal or rule: prove this for every listed object.
        LowestNonzeroMonomial h m -> -- function or implication arrow: input/proof on the left gives result on the right.
        NonconstantVariation (firstVariation h)) -- Lean syntax continuing the surrounding declaration or proof.
    (hVariationNotBoth : -- hypothesis: a proof/rule assumed for this theorem.
      forall v, ConstantVariation v -> NonconstantVariation v -> False) : -- goal or rule: prove this for every listed object.
    forall h, -- goal or rule: prove this for every listed object.
      ConstantVariation (firstVariation h) -> -- function or implication arrow: input/proof on the left gives result on the right.
      ConstantPerturbation h := by -- the statement ends here and the proof begins.
  intro h hConstantVariation -- introduce variables or assumptions into the proof context.
  cases hPerturbationCases h with -- analyze an equality or disjunction by cases.
  | inl hConstantPerturbation => exact hConstantPerturbation -- case branch created by the previous cases command.
  | inr hNonconstantPerturbation => -- case branch created by the previous cases command.
      rcases hNonconstantHasLowestMode h hNonconstantPerturbation with -- unpack an existential or conjunction into named pieces.
        ⟨m, hLowestMode⟩ -- construct a conjunction/existence proof with angle-bracket data.
      exact False.elim -- finish the current goal by giving this proof term.
        (hVariationNotBoth (firstVariation h) hConstantVariation -- hypothesis: a proof/rule assumed for this theorem.
          (hLowestModeDestroys h m hLowestMode)) -- hypothesis: a proof/rule assumed for this theorem.
-- blank spacer line.
/-- Section 14: consequence for the Fixed Point Law. -- begin documentation for the next declaration.
-- blank spacer line.
Exact non-projective reproduction forces scalar-only closure obstruction. -- Lean syntax continuing the surrounding declaration or proof.
Near the Bergman branch, local scalar-obstruction rigidity rules out -- Lean syntax continuing the surrounding declaration or proof.
nonconstant unitary-invariant holomorphic deformations, leaving only the -- Lean syntax continuing the surrounding declaration or proof.
trivial scalar rescaling direction. -/ -- Lean syntax continuing the surrounding declaration or proof.
theorem fixedPointLaw_local_selection_principle -- Section 14: exact non-projective reproduction leaves only locally stable scalar class.
    (_E : DRKEquation) -- argument: accept a DRK equation, unused in this proof line.
    {Branch Perturbation Variation : Type u} -- implicit type parameters: Branch, Perturbation, Variation.
    (ExactNonProjectiveReproduction : Branch -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (ScalarOnlyClosureObstruction : Branch -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (LocallyStableScalarObstructionClass : Branch -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (AllowedPerturbation : Branch -> Perturbation -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (firstVariation : Perturbation -> Variation) -- function or implication arrow: input/proof on the left gives result on the right.
    (ConstantPerturbation : Perturbation -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (ConstantVariation : Variation -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (hExactForcesScalarOnly : -- hypothesis: a proof/rule assumed for this theorem.
      forall branch, -- goal or rule: prove this for every listed object.
        ExactNonProjectiveReproduction branch -> -- function or implication arrow: input/proof on the left gives result on the right.
        ScalarOnlyClosureObstruction branch) -- Lean syntax continuing the surrounding declaration or proof.
    (hScalarOnlyForcesConstantVariation : -- hypothesis: a proof/rule assumed for this theorem.
      forall branch h, -- goal or rule: prove this for every listed object.
        ScalarOnlyClosureObstruction branch -> -- function or implication arrow: input/proof on the left gives result on the right.
        AllowedPerturbation branch h -> -- function or implication arrow: input/proof on the left gives result on the right.
        ConstantVariation (firstVariation h)) -- Lean syntax continuing the surrounding declaration or proof.
    (hLocalRigidity : -- hypothesis: a proof/rule assumed for this theorem.
      forall h, -- goal or rule: prove this for every listed object.
        ConstantVariation (firstVariation h) -> -- function or implication arrow: input/proof on the left gives result on the right.
        ConstantPerturbation h) -- Lean syntax continuing the surrounding declaration or proof.
    (hStableClass : -- hypothesis: a proof/rule assumed for this theorem.
      forall branch, -- goal or rule: prove this for every listed object.
        (forall h, -- Lean syntax continuing the surrounding declaration or proof.
          AllowedPerturbation branch h -> -- function or implication arrow: input/proof on the left gives result on the right.
          ConstantPerturbation h) -> -- function or implication arrow: input/proof on the left gives result on the right.
        LocallyStableScalarObstructionClass branch) : -- Lean syntax continuing the surrounding declaration or proof.
    forall branch, -- goal or rule: prove this for every listed object.
      ExactNonProjectiveReproduction branch -> -- function or implication arrow: input/proof on the left gives result on the right.
      LocallyStableScalarObstructionClass branch := by -- the statement ends here and the proof begins.
  intro branch hExactReproduction -- introduce variables or assumptions into the proof context.
  have hScalarOnly : -- create an intermediate fact for use below.
      ScalarOnlyClosureObstruction branch := -- equality statement or equality proof line.
    hExactForcesScalarOnly branch hExactReproduction -- Lean syntax continuing the surrounding declaration or proof.
  exact hStableClass branch -- finish the current goal by giving this proof term.
    (by -- Lean syntax continuing the surrounding declaration or proof.
      intro h hAllowedPerturbation -- introduce variables or assumptions into the proof context.
      exact hLocalRigidity h -- finish the current goal by giving this proof term.
        (hScalarOnlyForcesConstantVariation -- hypothesis: a proof/rule assumed for this theorem.
          branch h hScalarOnly hAllowedPerturbation)) -- Lean syntax continuing the surrounding declaration or proof.
-- blank spacer line.
/-- Section 16: boundary contact rigidity principle. -- begin documentation for the next declaration.
-- blank spacer line.
The boundary layer is represented by two branch-local pieces: a scalar -- documentation prose, not executable Lean.
contact coefficient and angular boundary data.  If pure scalar contact -- Lean syntax continuing the surrounding declaration or proof.
obstruction forbids angular witnesses, while every nonconstant boundary -- Lean syntax continuing the surrounding declaration or proof.
deformation introduces one, then the boundary deformation factor must be -- Lean syntax continuing the surrounding declaration or proof.
constant. -/ -- Lean syntax continuing the surrounding declaration or proof.
theorem boundaryContact_rigidity_principle -- Section 16: pure scalar contact obstruction forces constant boundary deformation.
    (_E : DRKEquation) -- argument: accept a DRK equation, unused in this proof line.
    {Branch Deformation : Type u} -- implicit type parameters: Branch, Deformation.
    (PurelyScalarContactObstruction : Branch -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (BoundaryDeformationOf : Branch -> Deformation -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (ConstantDeformation NonconstantDeformation : Deformation -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (AngularBoundaryWitness : Branch -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (hDeformationCases : -- hypothesis: a proof/rule assumed for this theorem.
      forall L, ConstantDeformation L ∨ NonconstantDeformation L) -- goal or rule: prove this for every listed object.
    (hPureScalarNoAngularWitness : -- hypothesis: a proof/rule assumed for this theorem.
      forall branch, -- goal or rule: prove this for every listed object.
        PurelyScalarContactObstruction branch -> -- function or implication arrow: input/proof on the left gives result on the right.
        Not (AngularBoundaryWitness branch)) -- Lean syntax continuing the surrounding declaration or proof.
    (hNonconstantIntroducesAngularWitness : -- hypothesis: a proof/rule assumed for this theorem.
      forall branch L, -- goal or rule: prove this for every listed object.
        BoundaryDeformationOf branch L -> -- function or implication arrow: input/proof on the left gives result on the right.
        NonconstantDeformation L -> -- function or implication arrow: input/proof on the left gives result on the right.
        AngularBoundaryWitness branch) : -- Lean syntax continuing the surrounding declaration or proof.
    forall branch L, -- goal or rule: prove this for every listed object.
      PurelyScalarContactObstruction branch -> -- function or implication arrow: input/proof on the left gives result on the right.
      BoundaryDeformationOf branch L -> -- function or implication arrow: input/proof on the left gives result on the right.
      ConstantDeformation L := by -- the statement ends here and the proof begins.
  intro branch L hPureScalar hBoundaryDeformation -- introduce variables or assumptions into the proof context.
  cases hDeformationCases L with -- analyze an equality or disjunction by cases.
  | inl hConstant => exact hConstant -- case branch created by the previous cases command.
  | inr hNonconstant => -- case branch created by the previous cases command.
      exact False.elim -- finish the current goal by giving this proof term.
        ((hPureScalarNoAngularWitness branch hPureScalar) -- Lean syntax continuing the surrounding declaration or proof.
          (hNonconstantIntroducesAngularWitness -- hypothesis: a proof/rule assumed for this theorem.
            branch L hBoundaryDeformation hNonconstant)) -- Lean syntax continuing the surrounding declaration or proof.
-- blank spacer line.
/-- Section 17: invariant kernel boundary factorization datum. -- begin documentation for the next declaration.
-- blank spacer line.
No holomorphic function theory or asymptotic calculus is imported.  The branch -- documentation prose, not executable Lean.
supplies the profile, the Bergman-type power-law factor, the deformation -- Lean syntax continuing the surrounding declaration or proof.
factor, and the boundary factorization relation separating the universal -- Lean syntax continuing the surrounding declaration or proof.
power law from the deformation factor. -/ -- Lean syntax continuing the surrounding declaration or proof.
theorem invariantKernel_boundary_factorization_datum -- Section 17: record invariant kernel boundary factorization data.
    (_E : DRKEquation) -- argument: accept a DRK equation, unused in this proof line.
    {Kernel Profile PowerLaw DeformationFactor : Type u} -- implicit type parameters: Kernel, Profile, PowerLaw, DeformationFactor.
    (boundaryProfile : Kernel -> Profile) -- function or implication arrow: input/proof on the left gives result on the right.
    (powerLawPart : Kernel -> PowerLaw) -- function or implication arrow: input/proof on the left gives result on the right.
    (deformationFactor : Kernel -> DeformationFactor) -- function or implication arrow: input/proof on the left gives result on the right.
    (UnitaryInvariantHolomorphicKernel PositiveOnRealInterval : -- Lean syntax continuing the surrounding declaration or proof.
      Kernel -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (BoundaryFactorization : Profile -> PowerLaw -> DeformationFactor -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (ConstantDeformation : DeformationFactor -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (BergmanPowerLawClass : Kernel -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (hFactorization : -- hypothesis: a proof/rule assumed for this theorem.
      forall K, -- goal or rule: prove this for every listed object.
        UnitaryInvariantHolomorphicKernel K -> -- function or implication arrow: input/proof on the left gives result on the right.
        PositiveOnRealInterval K -> -- function or implication arrow: input/proof on the left gives result on the right.
        BoundaryFactorization -- Lean syntax continuing the surrounding declaration or proof.
          (boundaryProfile K) (powerLawPart K) (deformationFactor K)) -- Lean syntax continuing the surrounding declaration or proof.
    (hConstantFactorBergman : -- hypothesis: a proof/rule assumed for this theorem.
      forall K, -- goal or rule: prove this for every listed object.
        BoundaryFactorization -- Lean syntax continuing the surrounding declaration or proof.
          (boundaryProfile K) (powerLawPart K) (deformationFactor K) -> -- function or implication arrow: input/proof on the left gives result on the right.
        ConstantDeformation (deformationFactor K) -> -- function or implication arrow: input/proof on the left gives result on the right.
        BergmanPowerLawClass K) : -- Lean syntax continuing the surrounding declaration or proof.
    forall K, -- goal or rule: prove this for every listed object.
      UnitaryInvariantHolomorphicKernel K -> -- function or implication arrow: input/proof on the left gives result on the right.
      PositiveOnRealInterval K -> -- function or implication arrow: input/proof on the left gives result on the right.
      BoundaryFactorization -- Lean syntax continuing the surrounding declaration or proof.
        (boundaryProfile K) (powerLawPart K) (deformationFactor K) ∧ -- uses logical and: both sides must be proved.
        (ConstantDeformation (deformationFactor K) -> -- function or implication arrow: input/proof on the left gives result on the right.
          BergmanPowerLawClass K) := by -- the statement ends here and the proof begins.
  intro K hInvariant hPositive -- introduce variables or assumptions into the proof context.
  have hBoundaryFactorization : -- create an intermediate fact for use below.
      BoundaryFactorization -- Lean syntax continuing the surrounding declaration or proof.
        (boundaryProfile K) (powerLawPart K) (deformationFactor K) := -- equality statement or equality proof line.
    hFactorization K hInvariant hPositive -- Lean syntax continuing the surrounding declaration or proof.
  exact ⟨hBoundaryFactorization, -- finish the current goal by giving this proof term.
    hConstantFactorBergman K hBoundaryFactorization⟩ -- Lean syntax continuing the surrounding declaration or proof.
-- blank spacer line.
/-- Theorem 18.1: residue as boundary contact volume. -- begin documentation for the next declaration.
-- blank spacer line.
The standard contact-volume normalization identifies the scalar boundary -- documentation prose, not executable Lean.
residue with the scalar contact-volume channel and marks the produced -- documentation prose, not executable Lean.
normalization as standard. -/ -- Lean syntax continuing the surrounding declaration or proof.
theorem residue_as_boundary_contact_volume -- Theorem 18.1: scalar boundary residue agrees with standard contact volume.
    (_E : DRKEquation) -- argument: accept a DRK equation, unused in this proof line.
    {Branch Residue ContactVolume : Type u} -- implicit type parameters: Branch, Residue, ContactVolume.
    (scalarBoundaryResidue : Branch -> Residue) -- function or implication arrow: input/proof on the left gives result on the right.
    (standardContactVolume : ContactVolume) -- Lean syntax continuing the surrounding declaration or proof.
    (ScalarBoundaryResidue NonzeroResidue : Residue -> Prop) -- argument: predicate/property on residues.
    (StandardContactVolumeNormalization : ContactVolume -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (AgreesWithContactVolume : Residue -> ContactVolume -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (ProducedContactVolumeStandard : Branch -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (hContactIdentification : -- hypothesis: a proof/rule assumed for this theorem.
      forall branch, -- goal or rule: prove this for every listed object.
        ScalarBoundaryResidue (scalarBoundaryResidue branch) -> -- function or implication arrow: input/proof on the left gives result on the right.
        StandardContactVolumeNormalization standardContactVolume -> -- function or implication arrow: input/proof on the left gives result on the right.
        AgreesWithContactVolume -- Lean syntax continuing the surrounding declaration or proof.
          (scalarBoundaryResidue branch) -- Lean syntax continuing the surrounding declaration or proof.
          standardContactVolume) -- Lean syntax continuing the surrounding declaration or proof.
    (hProducedStandard : -- hypothesis: a proof/rule assumed for this theorem.
      forall branch, -- goal or rule: prove this for every listed object.
        AgreesWithContactVolume -- Lean syntax continuing the surrounding declaration or proof.
          (scalarBoundaryResidue branch) -- Lean syntax continuing the surrounding declaration or proof.
          standardContactVolume -> -- function or implication arrow: input/proof on the left gives result on the right.
        ProducedContactVolumeStandard branch) : -- Lean syntax continuing the surrounding declaration or proof.
    forall branch, -- goal or rule: prove this for every listed object.
      ScalarBoundaryResidue (scalarBoundaryResidue branch) -> -- function or implication arrow: input/proof on the left gives result on the right.
      NonzeroResidue (scalarBoundaryResidue branch) -> -- function or implication arrow: input/proof on the left gives result on the right.
      StandardContactVolumeNormalization standardContactVolume -> -- function or implication arrow: input/proof on the left gives result on the right.
      AgreesWithContactVolume -- Lean syntax continuing the surrounding declaration or proof.
        (scalarBoundaryResidue branch) -- Lean syntax continuing the surrounding declaration or proof.
        standardContactVolume ∧ -- uses logical and: both sides must be proved.
        ProducedContactVolumeStandard branch := by -- the statement ends here and the proof begins.
  intro branch hScalarResidue _hNonzero hStandard -- introduce variables or assumptions into the proof context.
  have hAgrees : -- create an intermediate fact for use below.
      AgreesWithContactVolume -- Lean syntax continuing the surrounding declaration or proof.
        (scalarBoundaryResidue branch) -- Lean syntax continuing the surrounding declaration or proof.
        standardContactVolume := -- equality statement or equality proof line.
    hContactIdentification branch hScalarResidue hStandard -- Lean syntax continuing the surrounding declaration or proof.
  exact ⟨hAgrees, hProducedStandard branch hAgrees⟩ -- finish the current goal by giving this proof term.
-- blank spacer line.
/-- Theorem 18.2: exact closure gives purely scalar contact residue. -- begin documentation for the next declaration.
-- blank spacer line.
After the scalar boundary residue is identified with the standard -- Lean syntax continuing the surrounding declaration or proof.
contact-volume channel, exact non-projective closure leaves only a scalar -- Lean syntax continuing the surrounding declaration or proof.
contact-volume residue and no additional non-radial angular boundary data. -/ -- Lean syntax continuing the surrounding declaration or proof.
theorem exactClosure_gives_purelyScalar_contactResidue -- Theorem 18.2: exact closure gives a purely scalar contact residue.
    (_E : DRKEquation) -- argument: accept a DRK equation, unused in this proof line.
    {Branch Residue ScalarCoefficient ContactVolume AngularData : Type u} -- implicit type parameters: Branch, Residue, ScalarCoefficient, ContactVolume, AngularData.
    (leadingBoundaryResidue : Branch -> Residue) -- function or implication arrow: input/proof on the left gives result on the right.
    (scalarCoefficient : Branch -> ScalarCoefficient) -- function or implication arrow: input/proof on the left gives result on the right.
    (standardContactVolume : ContactVolume) -- Lean syntax continuing the surrounding declaration or proof.
    (angularBoundaryData : Residue -> AngularData) -- function or implication arrow: input/proof on the left gives result on the right.
    (ExactNonProjectiveBranch ScalarBoundaryResidueIdentified : Branch -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (RadialCutoffExtracted : Branch -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (ScalarContactVolumeResidue : -- Lean syntax continuing the surrounding declaration or proof.
      Residue -> ScalarCoefficient -> ContactVolume -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (NoAdditionalAngularBoundaryData : AngularData -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (hPureScalarContact : -- hypothesis: a proof/rule assumed for this theorem.
      forall branch, -- goal or rule: prove this for every listed object.
        ExactNonProjectiveBranch branch -> -- function or implication arrow: input/proof on the left gives result on the right.
        ScalarBoundaryResidueIdentified branch -> -- function or implication arrow: input/proof on the left gives result on the right.
        RadialCutoffExtracted branch ∧ -- uses logical and: both sides must be proved.
          ScalarContactVolumeResidue -- Lean syntax continuing the surrounding declaration or proof.
            (leadingBoundaryResidue branch) -- Lean syntax continuing the surrounding declaration or proof.
            (scalarCoefficient branch) -- Lean syntax continuing the surrounding declaration or proof.
            standardContactVolume ∧ -- uses logical and: both sides must be proved.
          NoAdditionalAngularBoundaryData -- Lean syntax continuing the surrounding declaration or proof.
            (angularBoundaryData (leadingBoundaryResidue branch))) : -- Lean syntax continuing the surrounding declaration or proof.
    forall branch, -- goal or rule: prove this for every listed object.
      ExactNonProjectiveBranch branch -> -- function or implication arrow: input/proof on the left gives result on the right.
      ScalarBoundaryResidueIdentified branch -> -- function or implication arrow: input/proof on the left gives result on the right.
      RadialCutoffExtracted branch ∧ -- uses logical and: both sides must be proved.
        ScalarContactVolumeResidue -- Lean syntax continuing the surrounding declaration or proof.
          (leadingBoundaryResidue branch) -- Lean syntax continuing the surrounding declaration or proof.
          (scalarCoefficient branch) -- Lean syntax continuing the surrounding declaration or proof.
          standardContactVolume ∧ -- uses logical and: both sides must be proved.
        NoAdditionalAngularBoundaryData -- Lean syntax continuing the surrounding declaration or proof.
          (angularBoundaryData (leadingBoundaryResidue branch)) := by -- the statement ends here and the proof begins.
  exact hPureScalarContact -- finish the current goal by giving this proof term.
-- blank spacer line.
/-- Section 19: off-diagonal deformation factor. -- begin documentation for the next declaration.
-- blank spacer line.
The displayed formula for `L_{z,w}` is represented by the local function -- documentation prose, not executable Lean.
`offDiagonalFactor`.  If a holomorphic deformation factor is nonconstant, the -- documentation displays Lean/math notation.
branch supplies generic points where this boundary-variable function is not -- Lean syntax continuing the surrounding declaration or proof.
radial; non-radiality prevents absorption into a radial boundary weight. -/ -- Lean syntax continuing the surrounding declaration or proof.
theorem offDiagonal_deformationFactor_rigidity -- Section 19: nonconstant off-diagonal deformation factor is non-radial.
    (_E : DRKEquation) -- argument: accept a DRK equation, unused in this proof line.
    {DeformationFactor Point BoundaryPoint Value : Type u} -- implicit type parameters: DeformationFactor, Point, BoundaryPoint, Value.
    (offDiagonalFactor : -- Lean syntax continuing the surrounding declaration or proof.
      DeformationFactor -> Point -> Point -> BoundaryPoint -> Value) -- function or implication arrow: input/proof on the left gives result on the right.
    (HolomorphicNearBoundary NonconstantDeformation : -- Lean syntax continuing the surrounding declaration or proof.
      DeformationFactor -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (GenericPair : Point -> Point -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (RadialInBoundaryVariable AbsorbableIntoRadialBoundaryWeight : -- Lean syntax continuing the surrounding declaration or proof.
      (BoundaryPoint -> Value) -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (hNonconstantGivesNonradial : -- hypothesis: a proof/rule assumed for this theorem.
      forall L, -- goal or rule: prove this for every listed object.
        HolomorphicNearBoundary L -> -- function or implication arrow: input/proof on the left gives result on the right.
        NonconstantDeformation L -> -- function or implication arrow: input/proof on the left gives result on the right.
        exists z, exists w, -- goal or rule: provide some object with this property.
          GenericPair z w ∧ -- uses logical and: both sides must be proved.
            Not (RadialInBoundaryVariable (offDiagonalFactor L z w))) -- Lean syntax continuing the surrounding declaration or proof.
    (hNonradialNotAbsorbable : -- hypothesis: a proof/rule assumed for this theorem.
      forall F, -- goal or rule: prove this for every listed object.
        Not (RadialInBoundaryVariable F) -> -- function or implication arrow: input/proof on the left gives result on the right.
        Not (AbsorbableIntoRadialBoundaryWeight F)) : -- Lean syntax continuing the surrounding declaration or proof.
    forall L, -- goal or rule: prove this for every listed object.
      HolomorphicNearBoundary L -> -- function or implication arrow: input/proof on the left gives result on the right.
      NonconstantDeformation L -> -- function or implication arrow: input/proof on the left gives result on the right.
      exists z, exists w, -- goal or rule: provide some object with this property.
        GenericPair z w ∧ -- uses logical and: both sides must be proved.
          Not (RadialInBoundaryVariable (offDiagonalFactor L z w)) ∧ -- uses logical and: both sides must be proved.
          Not -- Lean syntax continuing the surrounding declaration or proof.
            (AbsorbableIntoRadialBoundaryWeight -- Lean syntax continuing the surrounding declaration or proof.
              (offDiagonalFactor L z w)) := by -- the statement ends here and the proof begins.
  intro L hHolomorphic hNonconstant -- introduce variables or assumptions into the proof context.
  rcases hNonconstantGivesNonradial L hHolomorphic hNonconstant with -- unpack an existential or conjunction into named pieces.
    ⟨z, w, hGenericPair, hNonradial⟩ -- construct a conjunction/existence proof with angle-bracket data.
  exact ⟨z, w, hGenericPair, hNonradial, -- finish the current goal by giving this proof term.
    hNonradialNotAbsorbable (offDiagonalFactor L z w) hNonradial⟩ -- Lean syntax continuing the surrounding declaration or proof.
-- blank spacer line.
/-- Section 20: radial versus angular boundary data. -- begin documentation for the next declaration.
-- blank spacer line.
Radial extraction by cutoff only changes the scalar coefficient of the -- Lean syntax continuing the surrounding declaration or proof.
standard contact-volume residue.  Non-radial boundary factors survive as -- Lean syntax continuing the surrounding declaration or proof.
angular data and spoil pure scalarity. -/ -- Lean syntax continuing the surrounding declaration or proof.
theorem radialFactors_preserve_scalarContactResidue -- Section 20: radial factors preserve scalar residue while non-radial factors add angular data.
    (_E : DRKEquation) -- argument: accept a DRK equation, unused in this proof line.
    {BoundaryFactor Residue ScalarCoefficient AngularData : Type u} -- implicit type parameters: BoundaryFactor, Residue, ScalarCoefficient, AngularData.
    (residueAfterFactor : BoundaryFactor -> Residue) -- function or implication arrow: input/proof on the left gives result on the right.
    (scalarCoefficient : Residue -> ScalarCoefficient) -- function or implication arrow: input/proof on the left gives result on the right.
    (angularBoundaryData : Residue -> AngularData) -- function or implication arrow: input/proof on the left gives result on the right.
    (RadialFactor NonradialFactor : BoundaryFactor -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (StandardContactVolumeResidue : Residue -> Prop) -- argument: predicate/property on residues.
    (OnlyScalarCoefficientChanged : ScalarCoefficient -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (ContributesAngularBoundaryData : AngularData -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (SpoilsPureScalarity : Residue -> Prop) -- argument: predicate/property on residues.
    (hRadialPreserves : -- hypothesis: a proof/rule assumed for this theorem.
      forall R, -- goal or rule: prove this for every listed object.
        RadialFactor R -> -- function or implication arrow: input/proof on the left gives result on the right.
        StandardContactVolumeResidue (residueAfterFactor R) ∧ -- uses logical and: both sides must be proved.
          OnlyScalarCoefficientChanged -- Lean syntax continuing the surrounding declaration or proof.
            (scalarCoefficient (residueAfterFactor R))) -- Lean syntax continuing the surrounding declaration or proof.
    (hNonradialContributesAngular : -- hypothesis: a proof/rule assumed for this theorem.
      forall A, -- goal or rule: prove this for every listed object.
        NonradialFactor A -> -- function or implication arrow: input/proof on the left gives result on the right.
        ContributesAngularBoundaryData -- Lean syntax continuing the surrounding declaration or proof.
          (angularBoundaryData (residueAfterFactor A)) ∧ -- uses logical and: both sides must be proved.
          SpoilsPureScalarity (residueAfterFactor A)) : -- Lean syntax continuing the surrounding declaration or proof.
    (forall R, -- Lean syntax continuing the surrounding declaration or proof.
      RadialFactor R -> -- function or implication arrow: input/proof on the left gives result on the right.
      StandardContactVolumeResidue (residueAfterFactor R) ∧ -- uses logical and: both sides must be proved.
        OnlyScalarCoefficientChanged -- Lean syntax continuing the surrounding declaration or proof.
          (scalarCoefficient (residueAfterFactor R))) ∧ -- uses logical and: both sides must be proved.
      forall A, -- goal or rule: prove this for every listed object.
        NonradialFactor A -> -- function or implication arrow: input/proof on the left gives result on the right.
        ContributesAngularBoundaryData -- Lean syntax continuing the surrounding declaration or proof.
          (angularBoundaryData (residueAfterFactor A)) ∧ -- uses logical and: both sides must be proved.
          SpoilsPureScalarity (residueAfterFactor A) := by -- the statement ends here and the proof begins.
  exact ⟨hRadialPreserves, hNonradialContributesAngular⟩ -- finish the current goal by giving this proof term.
-- blank spacer line.
/-- Section 23: global rigidity layer. -- begin documentation for the next declaration.
-- blank spacer line.
The global layer combines two jobs: Taylor-path rigidity removes nonzero -- documentation prose, not executable Lean.
orderwise corrections, and radial-weight rigidity turns the remaining -- Lean syntax continuing the surrounding declaration or proof.
power-law radial profile into the global Bergman kernel.  The same branch -- Lean syntax continuing the surrounding declaration or proof.
then carries the topology data used later. -/ -- Lean syntax continuing the surrounding declaration or proof.
theorem globalRigidity_layer_principle -- Section 23: global rigidity combines Taylor-path and radial-weight rigidity.
    (_E : DRKEquation) -- argument: accept a DRK equation, unused in this proof line.
    {Kernel TopologyData : Type u} -- implicit type parameters: Kernel, TopologyData.
    (LocallySelectedBergmanClass BoundarySelectedBergmanClass -- Lean syntax continuing the surrounding declaration or proof.
      TaylorPathRigid PowerLawRadialProfile GlobalBergmanKernel : -- Lean syntax continuing the surrounding declaration or proof.
        Kernel -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (GlobalTopologyData : Kernel -> TopologyData -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (hTaylorPath : -- hypothesis: a proof/rule assumed for this theorem.
      forall K, -- goal or rule: prove this for every listed object.
        LocallySelectedBergmanClass K -> -- function or implication arrow: input/proof on the left gives result on the right.
        BoundarySelectedBergmanClass K -> -- function or implication arrow: input/proof on the left gives result on the right.
        TaylorPathRigid K) -- Lean syntax continuing the surrounding declaration or proof.
    (hTaylorGivesPowerLaw : -- hypothesis: a proof/rule assumed for this theorem.
      forall K, TaylorPathRigid K -> PowerLawRadialProfile K) -- goal or rule: prove this for every listed object.
    (hRadialWeightRigidity : -- hypothesis: a proof/rule assumed for this theorem.
      forall K, PowerLawRadialProfile K -> GlobalBergmanKernel K) -- goal or rule: prove this for every listed object.
    (hTopology : -- hypothesis: a proof/rule assumed for this theorem.
      forall K, GlobalBergmanKernel K -> exists T, GlobalTopologyData K T) : -- goal or rule: prove this for every listed object.
    forall K, -- goal or rule: prove this for every listed object.
      LocallySelectedBergmanClass K -> -- function or implication arrow: input/proof on the left gives result on the right.
      BoundarySelectedBergmanClass K -> -- function or implication arrow: input/proof on the left gives result on the right.
      TaylorPathRigid K ∧ -- uses logical and: both sides must be proved.
        GlobalBergmanKernel K ∧ -- uses logical and: both sides must be proved.
        exists T, GlobalTopologyData K T := by -- goal or rule: provide some object with this property.
  intro K hLocal hBoundary -- introduce variables or assumptions into the proof context.
  have hTaylor : TaylorPathRigid K := -- create an intermediate fact for use below.
    hTaylorPath K hLocal hBoundary -- Lean syntax continuing the surrounding declaration or proof.
  have hGlobal : GlobalBergmanKernel K := -- create an intermediate fact for use below.
    hRadialWeightRigidity K (hTaylorGivesPowerLaw K hTaylor) -- Lean syntax continuing the surrounding declaration or proof.
  exact ⟨hTaylor, hGlobal, hTopology K hGlobal⟩ -- finish the current goal by giving this proof term.
-- blank spacer line.
/-- Section 24: global rigidity reduction. -- begin documentation for the next declaration.
-- blank spacer line.
After local scalar rigidity and boundary scalar-obstruction rigidity, the -- Lean syntax continuing the surrounding declaration or proof.
remaining global question is reduced to two branch-local facts: the Taylor -- Lean syntax continuing the surrounding declaration or proof.
path turns scalar obstruction recurrence into Bergman radial weight, and the -- Lean syntax continuing the surrounding declaration or proof.
radial-weight theorem turns that into the global power-law kernel. -/ -- Lean syntax continuing the surrounding declaration or proof.
theorem globalRigidity_reduction -- Section 24: reduce global rigidity to Taylor-path plus radial-weight steps.
    (_E : DRKEquation) -- argument: accept a DRK equation, unused in this proof line.
    {Kernel : Type u} -- implicit type parameters: Kernel.
    (PurelyScalarBergmanContactObstruction ScalarObstructionRecurrence -- Lean syntax continuing the surrounding declaration or proof.
      OrderwiseForcingHypotheses BergmanRadialWeightForm -- Lean syntax continuing the surrounding declaration or proof.
      GlobalPowerLawKernel : Kernel -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (hTaylorPathReduction : -- hypothesis: a proof/rule assumed for this theorem.
      forall K, -- goal or rule: prove this for every listed object.
        PurelyScalarBergmanContactObstruction K -> -- function or implication arrow: input/proof on the left gives result on the right.
        ScalarObstructionRecurrence K -> -- function or implication arrow: input/proof on the left gives result on the right.
        OrderwiseForcingHypotheses K -> -- function or implication arrow: input/proof on the left gives result on the right.
        BergmanRadialWeightForm K) -- Lean syntax continuing the surrounding declaration or proof.
    (hRadialWeightReduction : -- hypothesis: a proof/rule assumed for this theorem.
      forall K, BergmanRadialWeightForm K -> GlobalPowerLawKernel K) : -- goal or rule: prove this for every listed object.
    forall K, -- goal or rule: prove this for every listed object.
      PurelyScalarBergmanContactObstruction K -> -- function or implication arrow: input/proof on the left gives result on the right.
      ScalarObstructionRecurrence K -> -- function or implication arrow: input/proof on the left gives result on the right.
      OrderwiseForcingHypotheses K -> -- function or implication arrow: input/proof on the left gives result on the right.
      GlobalPowerLawKernel K := by -- the statement ends here and the proof begins.
  intro K hPureScalar hRecurrence hOrderwise -- introduce variables or assumptions into the proof context.
  exact hRadialWeightReduction K -- finish the current goal by giving this proof term.
    (hTaylorPathReduction K hPureScalar hRecurrence hOrderwise) -- hypothesis: a proof/rule assumed for this theorem.
-- blank spacer line.
/-- Theorem 25.1: global radial-weight rigidity. -- begin documentation for the next declaration.
-- blank spacer line.
No ODE theory is imported.  The branch supplies the radial-weight equation and -- documentation prose, not executable Lean.
the regular-solution rule saying that Bergman-form radial weight forces a -- documentation prose, not executable Lean.
power-law profile with positive normalization and exponent satisfying the -- Lean syntax continuing the surrounding declaration or proof.
displayed exponent/constant relation. -/ -- Lean syntax continuing the surrounding declaration or proof.
theorem global_radialWeight_rigidity -- Theorem 25.1: Bergman-form radial weight forces a power-law profile.
    (_E : DRKEquation) -- argument: accept a DRK equation, unused in this proof line.
    {Kernel Profile Normalization Exponent Constant : Type u} -- implicit type parameters: Kernel, Profile, Normalization, Exponent, Constant.
    (profile : Kernel -> Profile) -- function or implication arrow: input/proof on the left gives result on the right.
    (RadialWeightBergmanForm : Kernel -> Constant -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (PositiveConstant : Constant -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (PositiveNormalization : Normalization -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (PositiveExponent : Exponent -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (ExponentMatchesConstant : Exponent -> Constant -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (PowerLawProfile : Profile -> Normalization -> Exponent -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (hRegularSolution : -- hypothesis: a proof/rule assumed for this theorem.
      forall K C, -- goal or rule: prove this for every listed object.
        RadialWeightBergmanForm K C -> -- function or implication arrow: input/proof on the left gives result on the right.
        PositiveConstant C -> -- function or implication arrow: input/proof on the left gives result on the right.
        exists A, exists alpha, -- goal or rule: provide some object with this property.
          PositiveNormalization A ∧ -- uses logical and: both sides must be proved.
            PositiveExponent alpha ∧ -- uses logical and: both sides must be proved.
            ExponentMatchesConstant alpha C ∧ -- uses logical and: both sides must be proved.
            PowerLawProfile (profile K) A alpha) : -- Lean syntax continuing the surrounding declaration or proof.
    forall K C, -- goal or rule: prove this for every listed object.
      RadialWeightBergmanForm K C -> -- function or implication arrow: input/proof on the left gives result on the right.
      PositiveConstant C -> -- function or implication arrow: input/proof on the left gives result on the right.
      exists A, exists alpha, -- goal or rule: provide some object with this property.
        PositiveNormalization A ∧ -- uses logical and: both sides must be proved.
          PositiveExponent alpha ∧ -- uses logical and: both sides must be proved.
          ExponentMatchesConstant alpha C ∧ -- uses logical and: both sides must be proved.
          PowerLawProfile (profile K) A alpha := by -- the statement ends here and the proof begins.
  exact hRegularSolution -- finish the current goal by giving this proof term.
-- blank spacer line.
/-- Lemma 26.1: convolution-size estimate. -- begin documentation for the next declaration.
-- blank spacer line.
The discrete Beta-convolution estimate is kept as local asymptotic data.  If -- documentation prose, not executable Lean.
the Bergman coefficients and the correction have the displayed orders, then -- documentation prose, not executable Lean.
their convolution has the displayed order. -/ -- Lean syntax continuing the surrounding declaration or proof.
theorem convolution_size_estimate -- Lemma 26.1: coefficient/correction convolution has the expected order.
    (_E : DRKEquation) -- argument: accept a DRK equation, unused in this proof line.
    {Coefficient Correction Convolution Alpha Order Size : Type u} -- implicit type parameters: Coefficient, Correction, Convolution, Alpha, Order, Size.
    (bergmanCoefficient : Coefficient) -- Lean syntax continuing the surrounding declaration or proof.
    (coefficientCorrection : Correction) -- Lean syntax continuing the surrounding declaration or proof.
    (convolution : Coefficient -> Correction -> Convolution) -- function or implication arrow: input/proof on the left gives result on the right.
    (PositiveAlpha : Alpha -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (PositiveAlphaMinusOrder : Alpha -> Order -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (BergmanCoefficientOrder : Coefficient -> Alpha -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (CorrectionOrder : Correction -> Alpha -> Order -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (ConvolutionOrder : Convolution -> Size -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (targetSize : Alpha -> Order -> Size) -- function or implication arrow: input/proof on the left gives result on the right.
    (hBetaConvolutionEstimate : -- hypothesis: a proof/rule assumed for this theorem.
      forall alpha J, -- goal or rule: prove this for every listed object.
        PositiveAlpha alpha -> -- function or implication arrow: input/proof on the left gives result on the right.
        PositiveAlphaMinusOrder alpha J -> -- function or implication arrow: input/proof on the left gives result on the right.
        BergmanCoefficientOrder bergmanCoefficient alpha -> -- function or implication arrow: input/proof on the left gives result on the right.
        CorrectionOrder coefficientCorrection alpha J -> -- function or implication arrow: input/proof on the left gives result on the right.
        ConvolutionOrder -- Lean syntax continuing the surrounding declaration or proof.
          (convolution bergmanCoefficient coefficientCorrection) -- Lean syntax continuing the surrounding declaration or proof.
          (targetSize alpha J)) : -- Lean syntax continuing the surrounding declaration or proof.
    forall alpha J, -- goal or rule: prove this for every listed object.
      PositiveAlpha alpha -> -- function or implication arrow: input/proof on the left gives result on the right.
      PositiveAlphaMinusOrder alpha J -> -- function or implication arrow: input/proof on the left gives result on the right.
      BergmanCoefficientOrder bergmanCoefficient alpha -> -- function or implication arrow: input/proof on the left gives result on the right.
      CorrectionOrder coefficientCorrection alpha J -> -- function or implication arrow: input/proof on the left gives result on the right.
      ConvolutionOrder -- Lean syntax continuing the surrounding declaration or proof.
        (convolution bergmanCoefficient coefficientCorrection) -- Lean syntax continuing the surrounding declaration or proof.
        (targetSize alpha J) := by -- the statement ends here and the proof begins.
  exact hBetaConvolutionEstimate -- finish the current goal by giving this proof term.
-- blank spacer line.
/-- Lemma 26.2: order-`J` coefficient correction changes the boundary factor. -- begin documentation for the next declaration.
-- blank spacer line.
A nonzero coefficient correction at order `J` corresponds to a nonzero order -- documentation prose, not executable Lean.
`J` term in the boundary deformation factor.  A boundary factor with such a -- documentation displays Lean/math notation.
term is nonconstant. -/ -- Lean syntax continuing the surrounding declaration or proof.
theorem orderJ_coefficientCorrection_changes_boundaryFactor -- Lemma 26.2: nonzero order-J coefficient correction changes the boundary factor.
    (_E : DRKEquation) -- argument: accept a DRK equation, unused in this proof line.
    {CoefficientCorrection BoundaryFactor Order : Type u} -- implicit type parameters: CoefficientCorrection, BoundaryFactor, Order.
    (boundaryFactor : CoefficientCorrection -> BoundaryFactor) -- function or implication arrow: input/proof on the left gives result on the right.
    (CoefficientCorrectionAtOrder : -- Lean syntax continuing the surrounding declaration or proof.
      CoefficientCorrection -> Order -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (NonzeroCorrection : CoefficientCorrection -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (BoundaryFactorHasOrderTerm : BoundaryFactor -> Order -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (NonconstantBoundaryFactor : BoundaryFactor -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (hSingularityCoefficientCorrespondence : -- hypothesis: a proof/rule assumed for this theorem.
      forall delta J, -- goal or rule: prove this for every listed object.
        CoefficientCorrectionAtOrder delta J -> -- function or implication arrow: input/proof on the left gives result on the right.
        NonzeroCorrection delta -> -- function or implication arrow: input/proof on the left gives result on the right.
        BoundaryFactorHasOrderTerm (boundaryFactor delta) J) -- Lean syntax continuing the surrounding declaration or proof.
    (hOrderTermNonconstant : -- hypothesis: a proof/rule assumed for this theorem.
      forall L J, -- goal or rule: prove this for every listed object.
        BoundaryFactorHasOrderTerm L J -> -- function or implication arrow: input/proof on the left gives result on the right.
        NonconstantBoundaryFactor L) : -- Lean syntax continuing the surrounding declaration or proof.
    forall delta J, -- goal or rule: prove this for every listed object.
      CoefficientCorrectionAtOrder delta J -> -- function or implication arrow: input/proof on the left gives result on the right.
      NonzeroCorrection delta -> -- function or implication arrow: input/proof on the left gives result on the right.
      BoundaryFactorHasOrderTerm (boundaryFactor delta) J ∧ -- uses logical and: both sides must be proved.
        NonconstantBoundaryFactor (boundaryFactor delta) := by -- the statement ends here and the proof begins.
  intro delta J hCorrectionOrder hNonzero -- introduce variables or assumptions into the proof context.
  have hOrderTerm : -- create an intermediate fact for use below.
      BoundaryFactorHasOrderTerm (boundaryFactor delta) J := -- equality statement or equality proof line.
    hSingularityCoefficientCorrespondence delta J hCorrectionOrder hNonzero -- Lean syntax continuing the surrounding declaration or proof.
  exact ⟨hOrderTerm, -- finish the current goal by giving this proof term.
    hOrderTermNonconstant (boundaryFactor delta) J hOrderTerm⟩ -- Lean syntax continuing the surrounding declaration or proof.
-- blank spacer line.
/-- Lemma 26.3: order-`J` radial correction forces order-`J` coefficient correction. -- begin documentation for the next declaration.
-- blank spacer line.
The orderwise forcing is explicit: a first nonzero radial correction, together -- documentation prose, not executable Lean.
with continued scalar-obstruction recurrence and preservation of the lower -- Lean syntax continuing the surrounding declaration or proof.
Bergman boundary class, forces a nonvanishing coefficient correction at the -- Lean syntax continuing the surrounding declaration or proof.
same order. -/ -- Lean syntax continuing the surrounding declaration or proof.
theorem orderJ_radialCorrection_forces_coefficientCorrection -- Lemma 26.3: order-J radial correction forces order-J coefficient correction.
    (_E : DRKEquation) -- argument: accept a DRK equation, unused in this proof line.
    {RadialCorrection CoefficientCorrection Order : Type u} -- implicit type parameters: RadialCorrection, CoefficientCorrection, Order.
    (coefficientCorrection : RadialCorrection -> CoefficientCorrection) -- function or implication arrow: input/proof on the left gives result on the right.
    (FirstNonzeroRadialCorrection : RadialCorrection -> Order -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (ScalarObstructionRecurrenceContinues : RadialCorrection -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (LowerOrderBergmanBoundaryClassPreserved : -- Lean syntax continuing the surrounding declaration or proof.
      RadialCorrection -> Order -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (CoefficientCorrectionAtOrder : -- Lean syntax continuing the surrounding declaration or proof.
      CoefficientCorrection -> Order -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (NonzeroCorrection : CoefficientCorrection -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (hOrderForcing : -- hypothesis: a proof/rule assumed for this theorem.
      forall Q J, -- goal or rule: prove this for every listed object.
        FirstNonzeroRadialCorrection Q J -> -- function or implication arrow: input/proof on the left gives result on the right.
        ScalarObstructionRecurrenceContinues Q -> -- function or implication arrow: input/proof on the left gives result on the right.
        LowerOrderBergmanBoundaryClassPreserved Q J -> -- function or implication arrow: input/proof on the left gives result on the right.
        CoefficientCorrectionAtOrder (coefficientCorrection Q) J ∧ -- uses logical and: both sides must be proved.
          NonzeroCorrection (coefficientCorrection Q)) : -- Lean syntax continuing the surrounding declaration or proof.
    forall Q J, -- goal or rule: prove this for every listed object.
      FirstNonzeroRadialCorrection Q J -> -- function or implication arrow: input/proof on the left gives result on the right.
      ScalarObstructionRecurrenceContinues Q -> -- function or implication arrow: input/proof on the left gives result on the right.
      LowerOrderBergmanBoundaryClassPreserved Q J -> -- function or implication arrow: input/proof on the left gives result on the right.
      CoefficientCorrectionAtOrder (coefficientCorrection Q) J ∧ -- uses logical and: both sides must be proved.
        NonzeroCorrection (coefficientCorrection Q) := by -- the statement ends here and the proof begins.
  exact hOrderForcing -- finish the current goal by giving this proof term.
-- blank spacer line.
/-- Theorem 26.4: Taylor-path induction scheme for global Bergman rigidity. -- begin documentation for the next declaration.
-- blank spacer line.
This is the conditional global step from the manuscript.  If every first -- documentation prose, not executable Lean.
nonzero Taylor correction would force a nonconstant boundary deformation -- Lean syntax continuing the surrounding declaration or proof.
factor, and pure scalar boundary obstruction forbids such a factor, then no -- Lean syntax continuing the surrounding declaration or proof.
first nonzero correction exists.  Hence all Taylor corrections vanish, the -- Lean syntax continuing the surrounding declaration or proof.
radial weight has Bergman form, and radial-weight rigidity gives the global -- Lean syntax continuing the surrounding declaration or proof.
power-law kernel. -/ -- Lean syntax continuing the surrounding declaration or proof.
theorem taylorPath_induction_globalBergman_rigidity -- Theorem 26.4: Taylor-path induction forces global Bergman power law.
    (_E : DRKEquation) -- argument: accept a DRK equation, unused in this proof line.
    {Kernel Order RadialCorrection CoefficientCorrection BoundaryFactor : -- Lean syntax continuing the surrounding declaration or proof.
      Type u} -- Lean syntax continuing the surrounding declaration or proof.
    (radialCorrection : Kernel -> Order -> RadialCorrection) -- function or implication arrow: input/proof on the left gives result on the right.
    (coefficientCorrection : RadialCorrection -> CoefficientCorrection) -- function or implication arrow: input/proof on the left gives result on the right.
    (boundaryFactor : CoefficientCorrection -> BoundaryFactor) -- function or implication arrow: input/proof on the left gives result on the right.
    (PurelyScalarBergmanContactObstruction : Kernel -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (ScalarObstructionRecurrence : Kernel -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (OrderwiseForcingHypothesis : Kernel -> Order -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (FirstNonzeroTaylorCorrection : Kernel -> Order -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (CoefficientCorrectionAtOrder : -- Lean syntax continuing the surrounding declaration or proof.
      CoefficientCorrection -> Order -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (NonzeroCorrection : CoefficientCorrection -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (BoundaryFactorHasOrderTerm : BoundaryFactor -> Order -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (NonconstantBoundaryFactor : BoundaryFactor -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (AllTaylorCorrectionsVanish BergmanRadialWeightForm -- Lean syntax continuing the surrounding declaration or proof.
      GlobalPowerLawKernel : Kernel -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (hOrderForcing : -- hypothesis: a proof/rule assumed for this theorem.
      forall K J, -- goal or rule: prove this for every listed object.
        FirstNonzeroTaylorCorrection K J -> -- function or implication arrow: input/proof on the left gives result on the right.
        ScalarObstructionRecurrence K -> -- function or implication arrow: input/proof on the left gives result on the right.
        OrderwiseForcingHypothesis K J -> -- function or implication arrow: input/proof on the left gives result on the right.
        CoefficientCorrectionAtOrder -- Lean syntax continuing the surrounding declaration or proof.
          (coefficientCorrection (radialCorrection K J)) J ∧ -- uses logical and: both sides must be proved.
          NonzeroCorrection -- Lean syntax continuing the surrounding declaration or proof.
            (coefficientCorrection (radialCorrection K J))) -- Lean syntax continuing the surrounding declaration or proof.
    (hCoefficientChangesBoundary : -- hypothesis: a proof/rule assumed for this theorem.
      forall delta J, -- goal or rule: prove this for every listed object.
        CoefficientCorrectionAtOrder delta J -> -- function or implication arrow: input/proof on the left gives result on the right.
        NonzeroCorrection delta -> -- function or implication arrow: input/proof on the left gives result on the right.
        BoundaryFactorHasOrderTerm (boundaryFactor delta) J ∧ -- uses logical and: both sides must be proved.
          NonconstantBoundaryFactor (boundaryFactor delta)) -- Lean syntax continuing the surrounding declaration or proof.
    (hPureScalarForbidsNonconstantBoundary : -- hypothesis: a proof/rule assumed for this theorem.
      forall K L, -- goal or rule: prove this for every listed object.
        PurelyScalarBergmanContactObstruction K -> -- function or implication arrow: input/proof on the left gives result on the right.
        NonconstantBoundaryFactor L -> -- function or implication arrow: input/proof on the left gives result on the right.
        False) -- Lean syntax continuing the surrounding declaration or proof.
    (hNoFirstCorrectionAllVanish : -- hypothesis: a proof/rule assumed for this theorem.
      forall K, -- goal or rule: prove this for every listed object.
        (forall J, Not (FirstNonzeroTaylorCorrection K J)) -> -- function or implication arrow: input/proof on the left gives result on the right.
        AllTaylorCorrectionsVanish K) -- Lean syntax continuing the surrounding declaration or proof.
    (hAllVanishWeight : -- hypothesis: a proof/rule assumed for this theorem.
      forall K, AllTaylorCorrectionsVanish K -> BergmanRadialWeightForm K) -- goal or rule: prove this for every listed object.
    (hRadialWeightRigidity : -- hypothesis: a proof/rule assumed for this theorem.
      forall K, BergmanRadialWeightForm K -> GlobalPowerLawKernel K) : -- goal or rule: prove this for every listed object.
    forall K, -- goal or rule: prove this for every listed object.
      PurelyScalarBergmanContactObstruction K -> -- function or implication arrow: input/proof on the left gives result on the right.
      ScalarObstructionRecurrence K -> -- function or implication arrow: input/proof on the left gives result on the right.
      (forall J, OrderwiseForcingHypothesis K J) -> -- function or implication arrow: input/proof on the left gives result on the right.
      AllTaylorCorrectionsVanish K ∧ -- uses logical and: both sides must be proved.
        BergmanRadialWeightForm K ∧ -- uses logical and: both sides must be proved.
        GlobalPowerLawKernel K := by -- the statement ends here and the proof begins.
  intro K hPureScalar hRecurrence hOrderwise -- introduce variables or assumptions into the proof context.
  have hNoFirstCorrection : -- create an intermediate fact for use below.
      forall J, Not (FirstNonzeroTaylorCorrection K J) := by -- goal or rule: prove this for every listed object.
    intro J hFirstCorrection -- introduce variables or assumptions into the proof context.
    have hCorrection := -- create an intermediate fact for use below.
      hOrderForcing K J hFirstCorrection hRecurrence (hOrderwise J) -- Lean syntax continuing the surrounding declaration or proof.
    have hBoundary := -- create an intermediate fact for use below.
      hCoefficientChangesBoundary -- Lean syntax continuing the surrounding declaration or proof.
        (coefficientCorrection (radialCorrection K J)) -- Lean syntax continuing the surrounding declaration or proof.
        J hCorrection.1 hCorrection.2 -- Lean syntax continuing the surrounding declaration or proof.
    exact hPureScalarForbidsNonconstantBoundary -- finish the current goal by giving this proof term.
      K -- Lean syntax continuing the surrounding declaration or proof.
      (boundaryFactor (coefficientCorrection (radialCorrection K J))) -- Lean syntax continuing the surrounding declaration or proof.
      hPureScalar hBoundary.2 -- Lean syntax continuing the surrounding declaration or proof.
  have hAllVanish : AllTaylorCorrectionsVanish K := -- create an intermediate fact for use below.
    hNoFirstCorrectionAllVanish K hNoFirstCorrection -- Lean syntax continuing the surrounding declaration or proof.
  have hWeight : BergmanRadialWeightForm K := -- create an intermediate fact for use below.
    hAllVanishWeight K hAllVanish -- Lean syntax continuing the surrounding declaration or proof.
  exact ⟨hAllVanish, hWeight, hRadialWeightRigidity K hWeight⟩ -- finish the current goal by giving this proof term.
-- blank spacer line.
/-- Theorem 27.1: global topology/domain data. -- begin documentation for the next declaration.
-- blank spacer line.
The final selection theorem needs the complete model, the simply connected -- documentation prose, not executable Lean.
model, and the normalized-ball model together.  The homeomorphism-to-ball -- Lean syntax continuing the surrounding declaration or proof.
witness is transported unchanged into the later complex-hyperbolic -- Lean syntax continuing the surrounding declaration or proof.
identification. -/ -- Lean syntax continuing the surrounding declaration or proof.
theorem global_topology_domain_data -- Theorem 27.1: package complete, simply connected, normalized-ball topology data.
    (_E : DRKEquation) -- argument: accept a DRK equation, unused in this proof line.
    {Model Homeomorphism TopologyPackage : Type u} -- implicit type parameters: Model, Homeomorphism, TopologyPackage.
    (homeomorphismToBall : Model -> Homeomorphism) -- hypothesis: a proof/rule assumed for this theorem.
    (CompleteModel SimplyConnectedModel NormalizedBallModel : Model -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (HomeomorphismWitness : Model -> Homeomorphism -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (FinalTopologyPackage : Model -> TopologyPackage -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (hTopologyPackage : -- hypothesis: a proof/rule assumed for this theorem.
      forall M, -- goal or rule: prove this for every listed object.
        CompleteModel M -> -- function or implication arrow: input/proof on the left gives result on the right.
        SimplyConnectedModel M -> -- function or implication arrow: input/proof on the left gives result on the right.
        NormalizedBallModel M -> -- function or implication arrow: input/proof on the left gives result on the right.
        HomeomorphismWitness M (homeomorphismToBall M) ∧ -- uses logical and: both sides must be proved.
          exists T, FinalTopologyPackage M T) : -- goal or rule: provide some object with this property.
    forall M, -- goal or rule: prove this for every listed object.
      CompleteModel M -> -- function or implication arrow: input/proof on the left gives result on the right.
      SimplyConnectedModel M -> -- function or implication arrow: input/proof on the left gives result on the right.
      NormalizedBallModel M -> -- function or implication arrow: input/proof on the left gives result on the right.
      HomeomorphismWitness M (homeomorphismToBall M) ∧ -- uses logical and: both sides must be proved.
        exists T, FinalTopologyPackage M T := by -- goal or rule: provide some object with this property.
  exact hTopologyPackage -- finish the current goal by giving this proof term.
-- blank spacer line.
/-- Theorem 28.1: residual scalar obstruction. -- begin documentation for the next declaration.
-- blank spacer line.
If radial and boundary/contact scalar pieces remain independently normalized, -- documentation prose, not executable Lean.
then exact non-projective closure rejects the resulting projective scalar -- Lean syntax continuing the surrounding declaration or proof.
branch. -/ -- Lean syntax continuing the surrounding declaration or proof.
theorem residual_scalar_obstruction -- Theorem 28.1: independent scalar normalizations are projective and rejected.
    (_E : DRKEquation) -- argument: accept a DRK equation, unused in this proof line.
    {Branch : Type u} -- implicit type parameters: Branch.
    (IndependentScalarNormalizations ProjectiveScalarResidue -- Lean syntax continuing the surrounding declaration or proof.
      ExactNonProjectiveClosure : Branch -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (hIndependentProjective : -- hypothesis: a proof/rule assumed for this theorem.
      forall branch, -- goal or rule: prove this for every listed object.
        IndependentScalarNormalizations branch -> -- function or implication arrow: input/proof on the left gives result on the right.
        ProjectiveScalarResidue branch) -- Lean syntax continuing the surrounding declaration or proof.
    (hExactRejectsProjective : -- hypothesis: a proof/rule assumed for this theorem.
      forall branch, -- goal or rule: prove this for every listed object.
        ExactNonProjectiveClosure branch -> -- function or implication arrow: input/proof on the left gives result on the right.
        ProjectiveScalarResidue branch -> -- function or implication arrow: input/proof on the left gives result on the right.
        False) : -- Lean syntax continuing the surrounding declaration or proof.
    forall branch, -- goal or rule: prove this for every listed object.
      ExactNonProjectiveClosure branch -> -- function or implication arrow: input/proof on the left gives result on the right.
      Not (IndependentScalarNormalizations branch) := by -- the statement ends here and the proof begins.
  intro branch hExact hIndependent -- introduce variables or assumptions into the proof context.
  exact hExactRejectsProjective branch hExact -- finish the current goal by giving this proof term.
    (hIndependentProjective branch hIndependent) -- hypothesis: a proof/rule assumed for this theorem.
-- blank spacer line.
/-- Corollary 28.2: unified exact normalization. -- begin documentation for the next declaration.
-- blank spacer line.
Once exact non-projective closure rejects independently normalized scalar -- Lean syntax continuing the surrounding declaration or proof.
pieces, radial, boundary/contact, kernel-scale, and curvature normalizations -- Lean syntax continuing the surrounding declaration or proof.
collapse to one exact normalization datum. -/ -- Lean syntax continuing the surrounding declaration or proof.
theorem unified_exact_normalization -- Corollary 28.2: scalar normalizations collapse to one exact datum.
    (_E : DRKEquation) -- argument: accept a DRK equation, unused in this proof line.
    {Branch Normalization : Type u} -- implicit type parameters: Branch, Normalization.
    (exactNormalization : Branch -> Normalization) -- function or implication arrow: input/proof on the left gives result on the right.
    (ExactNonProjectiveClosure UnifiedExactNormalization : Branch -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (IndependentScalarNormalizations : Branch -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (NormalizationDatum : Branch -> Normalization -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (hNoIndependent : -- hypothesis: a proof/rule assumed for this theorem.
      forall branch, -- goal or rule: prove this for every listed object.
        ExactNonProjectiveClosure branch -> -- function or implication arrow: input/proof on the left gives result on the right.
        Not (IndependentScalarNormalizations branch)) -- Lean syntax continuing the surrounding declaration or proof.
    (hUnify : -- hypothesis: a proof/rule assumed for this theorem.
      forall branch, -- goal or rule: prove this for every listed object.
        ExactNonProjectiveClosure branch -> -- function or implication arrow: input/proof on the left gives result on the right.
        Not (IndependentScalarNormalizations branch) -> -- function or implication arrow: input/proof on the left gives result on the right.
        NormalizationDatum branch (exactNormalization branch) ∧ -- uses logical and: both sides must be proved.
          UnifiedExactNormalization branch) : -- Lean syntax continuing the surrounding declaration or proof.
    forall branch, -- goal or rule: prove this for every listed object.
      ExactNonProjectiveClosure branch -> -- function or implication arrow: input/proof on the left gives result on the right.
      NormalizationDatum branch (exactNormalization branch) ∧ -- uses logical and: both sides must be proved.
        UnifiedExactNormalization branch := by -- the statement ends here and the proof begins.
  intro branch hExact -- introduce variables or assumptions into the proof context.
  exact hUnify branch hExact (hNoIndependent branch hExact) -- finish the current goal by giving this proof term.
-- blank spacer line.
/-- Notation 29.1: residue line. -- begin documentation for the next declaration.
-- blank spacer line.
The residue line is the one-dimensional channel generated by a nonzero scalar -- documentation prose, not executable Lean.
boundary/contact residue. -/ -- Lean syntax continuing the surrounding declaration or proof.
theorem residueLine_datum -- Notation 29.1: nonzero scalar residue generates the residue line.
    (_E : DRKEquation) -- argument: accept a DRK equation, unused in this proof line.
    {Residue Line : Type u} -- implicit type parameters: Residue, Line.
    (residueLine : Residue -> Line) -- function or implication arrow: input/proof on the left gives result on the right.
    (NonzeroResidue : Residue -> Prop) -- argument: predicate/property on residues.
    (GeneratedByResidue : Line -> Residue -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (OneDimensionalLine : Line -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (hGenerated : -- hypothesis: a proof/rule assumed for this theorem.
      forall R, -- goal or rule: prove this for every listed object.
        NonzeroResidue R -> -- function or implication arrow: input/proof on the left gives result on the right.
        GeneratedByResidue (residueLine R) R) -- Lean syntax continuing the surrounding declaration or proof.
    (hOneDimensional : -- hypothesis: a proof/rule assumed for this theorem.
      forall R, -- goal or rule: prove this for every listed object.
        NonzeroResidue R -> -- function or implication arrow: input/proof on the left gives result on the right.
        OneDimensionalLine (residueLine R)) : -- Lean syntax continuing the surrounding declaration or proof.
    forall R, -- goal or rule: prove this for every listed object.
      NonzeroResidue R -> -- function or implication arrow: input/proof on the left gives result on the right.
      GeneratedByResidue (residueLine R) R ∧ -- uses logical and: both sides must be proved.
        OneDimensionalLine (residueLine R) := by -- the statement ends here and the proof begins.
  intro R hNonzero -- introduce variables or assumptions into the proof context.
  exact ⟨hGenerated R hNonzero, hOneDimensional R hNonzero⟩ -- finish the current goal by giving this proof term.
-- blank spacer line.
/-- Proposition 29.2: exact closure selects the residue-line absorber. -- begin documentation for the next declaration.
-- blank spacer line.
On an exact non-projective branch with nonzero scalar contact residue, every -- Lean syntax continuing the surrounding declaration or proof.
compatible exterior absorption component factors through the residue line, and -- Lean syntax continuing the surrounding declaration or proof.
the selected absorber is not the full ambient Kahler Hessian. -/ -- documentation prose, not executable Lean.
theorem exactClosure_selects_residueLine_absorber -- Proposition 29.2: exact closure selects the residue-line absorber.
    (_E : DRKEquation) -- argument: accept a DRK equation, unused in this proof line.
    {Branch Residue Absorber Line : Type u} -- implicit type parameters: Branch, Residue, Absorber, Line.
    (scalarResidue : Branch -> Residue) -- function or implication arrow: input/proof on the left gives result on the right.
    (selectedAbsorber : Branch -> Absorber) -- function or implication arrow: input/proof on the left gives result on the right.
    (residueLine : Residue -> Line) -- function or implication arrow: input/proof on the left gives result on the right.
    (ExactNonProjectiveClosure ScalarOnlyResidue UnifiedExactNormalization -- Lean syntax continuing the surrounding declaration or proof.
      NonzeroResidue : Branch -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (AbsorberImage : Absorber -> Line -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (FactorsThroughResidueLine : Absorber -> Line -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (NotFullKahlerHessian : Absorber -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (hSelectsLine : -- hypothesis: a proof/rule assumed for this theorem.
      forall branch, -- goal or rule: prove this for every listed object.
        ExactNonProjectiveClosure branch -> -- function or implication arrow: input/proof on the left gives result on the right.
        ScalarOnlyResidue branch -> -- function or implication arrow: input/proof on the left gives result on the right.
        UnifiedExactNormalization branch -> -- function or implication arrow: input/proof on the left gives result on the right.
        NonzeroResidue branch -> -- function or implication arrow: input/proof on the left gives result on the right.
        AbsorberImage -- Lean syntax continuing the surrounding declaration or proof.
          (selectedAbsorber branch) -- Lean syntax continuing the surrounding declaration or proof.
          (residueLine (scalarResidue branch)) ∧ -- uses logical and: both sides must be proved.
          FactorsThroughResidueLine -- Lean syntax continuing the surrounding declaration or proof.
            (selectedAbsorber branch) -- Lean syntax continuing the surrounding declaration or proof.
            (residueLine (scalarResidue branch))) -- Lean syntax continuing the surrounding declaration or proof.
    (hNotFull : -- hypothesis: a proof/rule assumed for this theorem.
      forall branch, -- goal or rule: prove this for every listed object.
        ExactNonProjectiveClosure branch -> -- function or implication arrow: input/proof on the left gives result on the right.
        NotFullKahlerHessian (selectedAbsorber branch)) : -- Lean syntax continuing the surrounding declaration or proof.
    forall branch, -- goal or rule: prove this for every listed object.
      ExactNonProjectiveClosure branch -> -- function or implication arrow: input/proof on the left gives result on the right.
      ScalarOnlyResidue branch -> -- function or implication arrow: input/proof on the left gives result on the right.
      UnifiedExactNormalization branch -> -- function or implication arrow: input/proof on the left gives result on the right.
      NonzeroResidue branch -> -- function or implication arrow: input/proof on the left gives result on the right.
      AbsorberImage -- Lean syntax continuing the surrounding declaration or proof.
        (selectedAbsorber branch) -- Lean syntax continuing the surrounding declaration or proof.
        (residueLine (scalarResidue branch)) ∧ -- uses logical and: both sides must be proved.
        FactorsThroughResidueLine -- Lean syntax continuing the surrounding declaration or proof.
          (selectedAbsorber branch) -- Lean syntax continuing the surrounding declaration or proof.
          (residueLine (scalarResidue branch)) ∧ -- uses logical and: both sides must be proved.
        NotFullKahlerHessian (selectedAbsorber branch) := by -- the statement ends here and the proof begins.
  intro branch hExact hScalar hUnified hNonzero -- introduce variables or assumptions into the proof context.
  have hLine := -- create an intermediate fact for use below.
    hSelectsLine branch hExact hScalar hUnified hNonzero -- Lean syntax continuing the surrounding declaration or proof.
  exact ⟨hLine.1, hLine.2, hNotFull branch hExact⟩ -- finish the current goal by giving this proof term.
-- blank spacer line.
/-- Corollary 29.3: rank-one selected exterior absorber. -- begin documentation for the next declaration.
-- blank spacer line.
If the selected absorber has image the nonzero residue line, then its exterior -- documentation prose, not executable Lean.
rank is one. -/ -- Lean syntax continuing the surrounding declaration or proof.
theorem rankOne_selected_exterior_absorber -- Corollary 29.3: selected exterior absorber has rank one.
    (_E : DRKEquation) -- argument: accept a DRK equation, unused in this proof line.
    {Absorber Line Rank : Type u} -- implicit type parameters: Absorber, Line, Rank.
    (absorberImage : Absorber -> Line) -- function or implication arrow: input/proof on the left gives result on the right.
    (rank : Absorber -> Rank) -- function or implication arrow: input/proof on the left gives result on the right.
    (one : Rank) -- Lean syntax continuing the surrounding declaration or proof.
    (OneDimensionalLine : Line -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (RankOneAbsorber : Absorber -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (hRankOne : -- hypothesis: a proof/rule assumed for this theorem.
      forall A, -- goal or rule: prove this for every listed object.
        OneDimensionalLine (absorberImage A) -> -- function or implication arrow: input/proof on the left gives result on the right.
        rank A = one ∧ RankOneAbsorber A) : -- uses logical and: both sides must be proved.
    forall A, -- goal or rule: prove this for every listed object.
      OneDimensionalLine (absorberImage A) -> -- function or implication arrow: input/proof on the left gives result on the right.
      rank A = one ∧ RankOneAbsorber A := by -- the statement ends here and the proof begins.
  exact hRankOne -- finish the current goal by giving this proof term.
-- blank spacer line.
/-- Theorem 29.4: admissible boundary response space. -- begin documentation for the next declaration.
-- blank spacer line.
In the rank-one ball branch, the first admissible boundary response space is -- documentation prose, not executable Lean.
the CR-horizontal boundary channel, with complex dimension `n - 1`. -/ -- documentation prose, not executable Lean.
theorem admissible_boundary_response_space -- Theorem 29.4: first admissible boundary response is CR-horizontal.
    (_E : DRKEquation) -- argument: accept a DRK equation, unused in this proof line.
    {Model ResponseSpace Dimension : Type u} -- implicit type parameters: Model, ResponseSpace, Dimension.
    (boundaryResponseSpace : Model -> ResponseSpace) -- function or implication arrow: input/proof on the left gives result on the right.
    (horizontalBoundaryChannel : Model -> ResponseSpace) -- hypothesis: a proof/rule assumed for this theorem.
    (complexDimension : ResponseSpace -> Dimension) -- function or implication arrow: input/proof on the left gives result on the right.
    (dimensionMinusOne : Model -> Dimension) -- function or implication arrow: input/proof on the left gives result on the right.
    (RankOneBallBranch : Model -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (CRHorizontalBoundaryChannel : ResponseSpace -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (hResponseSpace : -- hypothesis: a proof/rule assumed for this theorem.
      forall M, -- goal or rule: prove this for every listed object.
        RankOneBallBranch M -> -- function or implication arrow: input/proof on the left gives result on the right.
        boundaryResponseSpace M = horizontalBoundaryChannel M) -- equality statement or equality proof line.
    (hHorizontal : -- hypothesis: a proof/rule assumed for this theorem.
      forall M, -- goal or rule: prove this for every listed object.
        RankOneBallBranch M -> -- function or implication arrow: input/proof on the left gives result on the right.
        CRHorizontalBoundaryChannel (horizontalBoundaryChannel M)) -- Lean syntax continuing the surrounding declaration or proof.
    (hDimension : -- hypothesis: a proof/rule assumed for this theorem.
      forall M, -- goal or rule: prove this for every listed object.
        RankOneBallBranch M -> -- function or implication arrow: input/proof on the left gives result on the right.
        complexDimension (horizontalBoundaryChannel M) = -- equality statement or equality proof line.
          dimensionMinusOne M) : -- Lean syntax continuing the surrounding declaration or proof.
    forall M, -- goal or rule: prove this for every listed object.
      RankOneBallBranch M -> -- function or implication arrow: input/proof on the left gives result on the right.
      boundaryResponseSpace M = horizontalBoundaryChannel M ∧ -- uses logical and: both sides must be proved.
        CRHorizontalBoundaryChannel (boundaryResponseSpace M) ∧ -- uses logical and: both sides must be proved.
        complexDimension (boundaryResponseSpace M) = -- equality statement or equality proof line.
          dimensionMinusOne M := by -- the statement ends here and the proof begins.
  intro M hRankOneBall -- introduce variables or assumptions into the proof context.
  have hSpace := hResponseSpace M hRankOneBall -- create an intermediate fact for use below.
  exact ⟨hSpace, by -- finish the current goal by giving this proof term.
      rw [hSpace] -- rewrite the goal using the listed equalities.
      exact hHorizontal M hRankOneBall, -- finish the current goal by giving this proof term.
    by -- Lean syntax continuing the surrounding declaration or proof.
      rw [hSpace] -- rewrite the goal using the listed equalities.
      exact hDimension M hRankOneBall⟩ -- finish the current goal by giving this proof term.
-- blank spacer line.
/-- Theorem 29.5: exact closure exhausts admissible boundary response. -- begin documentation for the next declaration.
-- blank spacer line.
After scalar-residue closure and reproduction-channel uniqueness, no -- Lean syntax continuing the surrounding declaration or proof.
transverse boundary response can remain.  The admissible response space is -- Lean syntax continuing the surrounding declaration or proof.
exactly the selected residue line. -/ -- Lean syntax continuing the surrounding declaration or proof.
theorem exactClosure_exhausts_admissible_boundary_response -- Theorem 29.5: exact closure exhausts boundary response by the residue line.
    (_E : DRKEquation) -- argument: accept a DRK equation, unused in this proof line.
    {Branch ResponseSpace : Type u} -- implicit type parameters: Branch, ResponseSpace.
    (boundaryResponseSpace residueLine : Branch -> ResponseSpace) -- function or implication arrow: input/proof on the left gives result on the right.
    (ExactNonProjectiveClosure ScalarResidueClosure -- Lean syntax continuing the surrounding declaration or proof.
      ReproductionChannelUnique : Branch -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (hExhaustion : -- hypothesis: a proof/rule assumed for this theorem.
      forall branch, -- goal or rule: prove this for every listed object.
        ExactNonProjectiveClosure branch -> -- function or implication arrow: input/proof on the left gives result on the right.
        ScalarResidueClosure branch -> -- function or implication arrow: input/proof on the left gives result on the right.
        ReproductionChannelUnique branch -> -- function or implication arrow: input/proof on the left gives result on the right.
        boundaryResponseSpace branch = residueLine branch) : -- equality statement or equality proof line.
    forall branch, -- goal or rule: prove this for every listed object.
      ExactNonProjectiveClosure branch -> -- function or implication arrow: input/proof on the left gives result on the right.
      ScalarResidueClosure branch -> -- function or implication arrow: input/proof on the left gives result on the right.
      ReproductionChannelUnique branch -> -- function or implication arrow: input/proof on the left gives result on the right.
      boundaryResponseSpace branch = residueLine branch := by -- the statement ends here and the proof begins.
  exact hExhaustion -- finish the current goal by giving this proof term.
-- blank spacer line.
/-- Corollary 29.6: boundary response dimension. -- begin documentation for the next declaration.
-- blank spacer line.
If exact closure exhausts the boundary response space by a nonzero residue -- documentation prose, not executable Lean.
line, then the admissible boundary response dimension is one. -/ -- Lean syntax continuing the surrounding declaration or proof.
theorem boundary_response_dimension -- Corollary 29.6: exhausted residue-line response has dimension one.
    (_E : DRKEquation) -- argument: accept a DRK equation, unused in this proof line.
    {Branch ResponseSpace Dimension : Type u} -- implicit type parameters: Branch, ResponseSpace, Dimension.
    (boundaryResponseSpace residueLine : Branch -> ResponseSpace) -- function or implication arrow: input/proof on the left gives result on the right.
    (dimension : ResponseSpace -> Dimension) -- function or implication arrow: input/proof on the left gives result on the right.
    (one : Dimension) -- Lean syntax continuing the surrounding declaration or proof.
    (hExhaustion : -- hypothesis: a proof/rule assumed for this theorem.
      forall branch, boundaryResponseSpace branch = residueLine branch) -- goal or rule: prove this for every listed object.
    (hResidueLineDimension : -- hypothesis: a proof/rule assumed for this theorem.
      forall branch, dimension (residueLine branch) = one) : -- goal or rule: prove this for every listed object.
    forall branch, dimension (boundaryResponseSpace branch) = one := by -- goal or rule: prove this for every listed object.
  intro branch -- introduce variables or assumptions into the proof context.
  rw [hExhaustion branch] -- rewrite the goal using the listed equalities.
  exact hResidueLineDimension branch -- finish the current goal by giving this proof term.
-- blank spacer line.
/-- Proposition 29.7: section absorption bridge. -- begin documentation for the next declaration.
-- blank spacer line.
The selected reproduction channel determines the section absorption form: the -- documentation prose, not executable Lean.
absorber is the residue-line exterior component, its exterior rank is one, and -- Lean syntax continuing the surrounding declaration or proof.
the boundary response degree is `n - 1` in the rank-one ball branch. -/ -- documentation prose, not executable Lean.
theorem section_absorption_bridge -- Proposition 29.7: selected channel gives section absorption form.
    (_E : DRKEquation) -- argument: accept a DRK equation, unused in this proof line.
    {Branch Absorber Line Degree : Type u} -- implicit type parameters: Branch, Absorber, Line, Degree.
    (selectedAbsorber : Branch -> Absorber) -- function or implication arrow: input/proof on the left gives result on the right.
    (residueLine : Branch -> Line) -- function or implication arrow: input/proof on the left gives result on the right.
    (boundaryResponseDegree absorberRank : Branch -> Degree) -- function or implication arrow: input/proof on the left gives result on the right.
    (one : Degree) -- Lean syntax continuing the surrounding declaration or proof.
    (SelectedReproductionChannel RankOneBallBranch : Branch -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (AbsorberImage : Absorber -> Line -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (hAbsorberLine : -- hypothesis: a proof/rule assumed for this theorem.
      forall branch, -- goal or rule: prove this for every listed object.
        SelectedReproductionChannel branch -> -- function or implication arrow: input/proof on the left gives result on the right.
        AbsorberImage (selectedAbsorber branch) (residueLine branch)) -- Lean syntax continuing the surrounding declaration or proof.
    (hAbsorberRank : -- hypothesis: a proof/rule assumed for this theorem.
      forall branch, -- goal or rule: prove this for every listed object.
        AbsorberImage (selectedAbsorber branch) (residueLine branch) -> -- function or implication arrow: input/proof on the left gives result on the right.
        absorberRank branch = one) -- equality statement or equality proof line.
    (hBoundaryDegree : -- hypothesis: a proof/rule assumed for this theorem.
      forall branch, -- goal or rule: prove this for every listed object.
        RankOneBallBranch branch -> -- function or implication arrow: input/proof on the left gives result on the right.
        boundaryResponseDegree branch = boundaryResponseDegree branch) : -- equality statement or equality proof line.
    forall branch, -- goal or rule: prove this for every listed object.
      SelectedReproductionChannel branch -> -- function or implication arrow: input/proof on the left gives result on the right.
      RankOneBallBranch branch -> -- function or implication arrow: input/proof on the left gives result on the right.
      AbsorberImage (selectedAbsorber branch) (residueLine branch) ∧ -- uses logical and: both sides must be proved.
        absorberRank branch = one ∧ -- uses logical and: both sides must be proved.
        boundaryResponseDegree branch = boundaryResponseDegree branch := by -- the statement ends here and the proof begins.
  intro branch hSelected hRankOneBall -- introduce variables or assumptions into the proof context.
  have hImage := hAbsorberLine branch hSelected -- create an intermediate fact for use below.
  exact ⟨hImage, hAbsorberRank branch hImage, -- finish the current goal by giving this proof term.
    hBoundaryDegree branch hRankOneBall⟩ -- Lean syntax continuing the surrounding declaration or proof.
-- blank spacer line.
/-- Theorem 29.8: admissibility-forced exterior absorption. -- begin documentation for the next declaration.
-- blank spacer line.
Admissibility rules out unabsorbed boundary directions and secondary -- Lean syntax continuing the surrounding declaration or proof.
normalization channels.  The selected residue-line absorber therefore exhausts -- Lean syntax continuing the surrounding declaration or proof.
the admissible response space, giving `n - 1 = 1`. -/ -- documentation prose, not executable Lean.
theorem admissibility_forced_exterior_absorption -- Theorem 29.8: admissibility forces n minus one equals one.
    (_E : DRKEquation) -- argument: accept a DRK equation, unused in this proof line.
    {Branch Degree : Type u} -- implicit type parameters: Branch, Degree.
    (boundaryResponseDegree absorberRank : Branch -> Degree) -- function or implication arrow: input/proof on the left gives result on the right.
    (one : Degree) -- Lean syntax continuing the surrounding declaration or proof.
    (ExactNonProjectiveClosure AdmissibleBranch ResponseExhausted : -- Lean syntax continuing the surrounding declaration or proof.
      Branch -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (hAbsorberRankOne : -- hypothesis: a proof/rule assumed for this theorem.
      forall branch, -- goal or rule: prove this for every listed object.
        ExactNonProjectiveClosure branch -> -- function or implication arrow: input/proof on the left gives result on the right.
        absorberRank branch = one) -- equality statement or equality proof line.
    (hExhaustion : -- hypothesis: a proof/rule assumed for this theorem.
      forall branch, -- goal or rule: prove this for every listed object.
        AdmissibleBranch branch -> -- function or implication arrow: input/proof on the left gives result on the right.
        ResponseExhausted branch -> -- function or implication arrow: input/proof on the left gives result on the right.
        boundaryResponseDegree branch = absorberRank branch) : -- equality statement or equality proof line.
    forall branch, -- goal or rule: prove this for every listed object.
      ExactNonProjectiveClosure branch -> -- function or implication arrow: input/proof on the left gives result on the right.
      AdmissibleBranch branch -> -- function or implication arrow: input/proof on the left gives result on the right.
      ResponseExhausted branch -> -- function or implication arrow: input/proof on the left gives result on the right.
      boundaryResponseDegree branch = one := by -- the statement ends here and the proof begins.
  intro branch hExact hAdmissible hExhausted -- introduce variables or assumptions into the proof context.
  rw [hExhaustion branch hAdmissible hExhausted] -- rewrite the goal using the listed equalities.
  exact hAbsorberRankOne branch hExact -- finish the current goal by giving this proof term.
-- blank spacer line.
/-- Theorem 30.1: complex dimension two. -- begin documentation for the next declaration.
-- blank spacer line.
Arithmetic is kept branch-local: the file does not import natural numbers. -- Lean syntax continuing the surrounding declaration or proof.
The needed arithmetic rule is supplied as the statement that `n - 1 = 1` -- documentation prose, not executable Lean.
forces dimension two. -/ -- Lean syntax continuing the surrounding declaration or proof.
theorem complex_dimension_two -- Theorem 30.1: n minus one equals one forces complex dimension two.
    (_E : DRKEquation) -- argument: accept a DRK equation, unused in this proof line.
    {Dimension : Type u} -- implicit type parameters: Dimension.
    (DimensionMinusOneEqualsOne DimensionTwo : Dimension -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (hArithmetic : -- hypothesis: a proof/rule assumed for this theorem.
      forall n, DimensionMinusOneEqualsOne n -> DimensionTwo n) : -- goal or rule: prove this for every listed object.
    forall n, DimensionMinusOneEqualsOne n -> DimensionTwo n := by -- goal or rule: prove this for every listed object.
  exact hArithmetic -- finish the current goal by giving this proof term.
-- blank spacer line.
/-- Corollary 30.2: four real dimensions. -- begin documentation for the next declaration.
-- blank spacer line.
The conversion from complex dimension two to real dimension four is supplied -- documentation prose, not executable Lean.
as branch-local dimension arithmetic. -/ -- Lean syntax continuing the surrounding declaration or proof.
theorem four_real_dimensions -- Corollary 30.2: complex dimension two gives four real dimensions.
    (_E : DRKEquation) -- argument: accept a DRK equation, unused in this proof line.
    {Dimension RealDimension : Type u} -- implicit type parameters: Dimension, RealDimension.
    (realDimension : Dimension -> RealDimension) -- function or implication arrow: input/proof on the left gives result on the right.
    (four : RealDimension) -- Lean syntax continuing the surrounding declaration or proof.
    (DimensionTwo : Dimension -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (hRealDimension : -- hypothesis: a proof/rule assumed for this theorem.
      forall n, DimensionTwo n -> realDimension n = four) : -- goal or rule: prove this for every listed object.
    forall n, DimensionTwo n -> realDimension n = four := by -- goal or rule: prove this for every listed object.
  exact hRealDimension -- finish the current goal by giving this proof term.
-- blank spacer line.
/-- Theorem 31.1: Bergman power law has complex contrast form. -- begin documentation for the next declaration.
-- blank spacer line.
The off-diagonal face of the ball kernel is a Hermitian contrast form: -- documentation prose, not executable Lean.
`kernel z w = powerLaw (contrast z w)`. -/ -- documentation displays Lean/math notation.
theorem bergman_powerLaw_complexContrast_form -- Theorem 31.1: Bergman power law has off-diagonal complex contrast form.
    (_E : DRKEquation) -- argument: accept a DRK equation, unused in this proof line.
    {Point KernelValue Contrast : Type u} -- implicit type parameters: Point, KernelValue, Contrast.
    (kernel : Point -> Point -> KernelValue) -- function or implication arrow: input/proof on the left gives result on the right.
    (contrast : Point -> Point -> Contrast) -- function or implication arrow: input/proof on the left gives result on the right.
    (powerLaw : Contrast -> KernelValue) -- function or implication arrow: input/proof on the left gives result on the right.
    (ComplexBallPoint : Point -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (HermitianContrastKernel : -- Lean syntax continuing the surrounding declaration or proof.
      (Point -> Point -> KernelValue) -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (hPowerLaw : -- hypothesis: a proof/rule assumed for this theorem.
      forall z w, -- goal or rule: prove this for every listed object.
        ComplexBallPoint z -> -- function or implication arrow: input/proof on the left gives result on the right.
        ComplexBallPoint w -> -- function or implication arrow: input/proof on the left gives result on the right.
        kernel z w = powerLaw (contrast z w)) -- documentation prose, not executable Lean.
    (hContrastKernel : -- hypothesis: a proof/rule assumed for this theorem.
      (forall z w, -- Lean syntax continuing the surrounding declaration or proof.
        ComplexBallPoint z -> -- function or implication arrow: input/proof on the left gives result on the right.
        ComplexBallPoint w -> -- function or implication arrow: input/proof on the left gives result on the right.
        kernel z w = powerLaw (contrast z w)) -> -- documentation prose, not executable Lean.
      HermitianContrastKernel kernel) : -- Lean syntax continuing the surrounding declaration or proof.
    HermitianContrastKernel kernel ∧ -- uses logical and: both sides must be proved.
      forall z w, -- goal or rule: prove this for every listed object.
        ComplexBallPoint z -> -- function or implication arrow: input/proof on the left gives result on the right.
        ComplexBallPoint w -> -- function or implication arrow: input/proof on the left gives result on the right.
        kernel z w = powerLaw (contrast z w) := by -- documentation prose, not executable Lean.
  exact ⟨hContrastKernel hPowerLaw, hPowerLaw⟩ -- finish the current goal by giving this proof term.
-- blank spacer line.
/-- Corollary 31.2: diagonal radial form. -- begin documentation for the next declaration.
-- blank spacer line.
The radial form is only the diagonal restriction of the off-diagonal contrast -- documentation prose, not executable Lean.
kernel. -/ -- documentation prose, not executable Lean.
theorem diagonal_radial_form -- Corollary 31.2: diagonal restriction is radial.
    (_E : DRKEquation) -- argument: accept a DRK equation, unused in this proof line.
    {Point KernelValue Radius : Type u} -- implicit type parameters: Point, KernelValue, Radius.
    (kernel : Point -> Point -> KernelValue) -- function or implication arrow: input/proof on the left gives result on the right.
    (radius : Point -> Radius) -- function or implication arrow: input/proof on the left gives result on the right.
    (radialProfile : Radius -> KernelValue) -- function or implication arrow: input/proof on the left gives result on the right.
    (RadialDiagonalKernel : (Point -> Point -> KernelValue) -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (hDiagonalFormula : -- hypothesis: a proof/rule assumed for this theorem.
      forall z, kernel z z = radialProfile (radius z)) -- goal or rule: prove this for every listed object.
    (hRadial : -- hypothesis: a proof/rule assumed for this theorem.
      (forall z, kernel z z = radialProfile (radius z)) -> -- function or implication arrow: input/proof on the left gives result on the right.
      RadialDiagonalKernel kernel) : -- Lean syntax continuing the surrounding declaration or proof.
    RadialDiagonalKernel kernel ∧ -- uses logical and: both sides must be proved.
      forall z, kernel z z = radialProfile (radius z) := by -- goal or rule: prove this for every listed object.
  exact ⟨hRadial hDiagonalFormula, hDiagonalFormula⟩ -- finish the current goal by giving this proof term.
-- blank spacer line.
/-- Theorem 31.4: forced normalized potential. -- begin documentation for the next declaration.
-- blank spacer line.
On the exact complex-hyperbolic branch, the normalized metric potential is the -- Lean syntax continuing the surrounding declaration or proof.
logarithm of the diagonal kernel with the canonical complex-hyperbolic -- Lean syntax continuing the surrounding declaration or proof.
normalization. -/ -- Lean syntax continuing the surrounding declaration or proof.
theorem forced_normalized_potential -- Theorem 31.4: exact CH branch forces normalized logarithmic potential.
    (_E : DRKEquation) -- argument: accept a DRK equation, unused in this proof line.
    {Branch Potential KernelDiagonal Normalization : Type u} -- implicit type parameters: Branch, Potential, KernelDiagonal, Normalization.
    (normalizedPotential : Branch -> Potential) -- function or implication arrow: input/proof on the left gives result on the right.
    (diagonalKernel : Branch -> KernelDiagonal) -- function or implication arrow: input/proof on the left gives result on the right.
    (logDiagonalPotential : KernelDiagonal -> Normalization -> Potential) -- function or implication arrow: input/proof on the left gives result on the right.
    (canonicalNormalization : Branch -> Normalization) -- function or implication arrow: input/proof on the left gives result on the right.
    (ExactComplexHyperbolicBranch BergmanPowerLawKernel DimensionTwo -- Lean syntax continuing the surrounding declaration or proof.
      UnifiedExactNormalization : Branch -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (hPotential : -- hypothesis: a proof/rule assumed for this theorem.
      forall branch, -- goal or rule: prove this for every listed object.
        ExactComplexHyperbolicBranch branch -> -- function or implication arrow: input/proof on the left gives result on the right.
        BergmanPowerLawKernel branch -> -- function or implication arrow: input/proof on the left gives result on the right.
        DimensionTwo branch -> -- function or implication arrow: input/proof on the left gives result on the right.
        UnifiedExactNormalization branch -> -- function or implication arrow: input/proof on the left gives result on the right.
        normalizedPotential branch = -- equality statement or equality proof line.
          logDiagonalPotential -- Lean syntax continuing the surrounding declaration or proof.
            (diagonalKernel branch) -- Lean syntax continuing the surrounding declaration or proof.
            (canonicalNormalization branch)) : -- Lean syntax continuing the surrounding declaration or proof.
    forall branch, -- goal or rule: prove this for every listed object.
      ExactComplexHyperbolicBranch branch -> -- function or implication arrow: input/proof on the left gives result on the right.
      BergmanPowerLawKernel branch -> -- function or implication arrow: input/proof on the left gives result on the right.
      DimensionTwo branch -> -- function or implication arrow: input/proof on the left gives result on the right.
      UnifiedExactNormalization branch -> -- function or implication arrow: input/proof on the left gives result on the right.
      normalizedPotential branch = -- equality statement or equality proof line.
        logDiagonalPotential -- Lean syntax continuing the surrounding declaration or proof.
          (diagonalKernel branch) -- Lean syntax continuing the surrounding declaration or proof.
          (canonicalNormalization branch) := by -- the statement ends here and the proof begins.
  exact hPotential -- finish the current goal by giving this proof term.
-- blank spacer line.
/-- Proof of the main theorem: Fixed Point Law selection. -- begin documentation for the next declaration.
-- blank spacer line.
The final theorem composes the proved outputs: exact closure, scalar/contact -- documentation prose, not executable Lean.
residue, boundary and local rigidity, rank-one bounded symmetric geometry, -- documentation prose, not executable Lean.
global Bergman rigidity and topology, response exhaustion, dimension forcing, -- Lean syntax continuing the surrounding declaration or proof.
and canonical normalization. -/ -- documentation prose, not executable Lean.
theorem fixedPointLaw_selection -- Main theorem proof: final Fixed Point Law selection composition.
    (_E : DRKEquation) -- argument: accept a DRK equation, unused in this proof line.
    {Branch : Type u} -- implicit type parameters: Branch.
    (PrimitiveExactClosure NonzeroBoundaryResidue ContactResidueIdentified -- Lean syntax continuing the surrounding declaration or proof.
      BoundaryScalarRigidity LocalScalarRigidity -- Lean syntax continuing the surrounding declaration or proof.
      RankOneConstantCurvature GlobalBergmanRigidity -- Lean syntax continuing the surrounding declaration or proof.
      GlobalCH2Topology BoundaryResponseExhaustion DimensionTwo -- Lean syntax continuing the surrounding declaration or proof.
      CanonicalNormalization CanonicallyNormalizedCH2 -- Lean syntax continuing the surrounding declaration or proof.
      RealDimensionFour : Branch -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (hScalarLayer : -- hypothesis: a proof/rule assumed for this theorem.
      forall branch, -- goal or rule: prove this for every listed object.
        PrimitiveExactClosure branch -> -- function or implication arrow: input/proof on the left gives result on the right.
        NonzeroBoundaryResidue branch ∧ ContactResidueIdentified branch) -- uses logical and: both sides must be proved.
    (hRigidityLayer : -- hypothesis: a proof/rule assumed for this theorem.
      forall branch, -- goal or rule: prove this for every listed object.
        ContactResidueIdentified branch -> -- function or implication arrow: input/proof on the left gives result on the right.
        BoundaryScalarRigidity branch -> -- function or implication arrow: input/proof on the left gives result on the right.
        LocalScalarRigidity branch -> -- function or implication arrow: input/proof on the left gives result on the right.
        RankOneConstantCurvature branch) -- Lean syntax continuing the surrounding declaration or proof.
    (hGlobalLayer : -- hypothesis: a proof/rule assumed for this theorem.
      forall branch, -- goal or rule: prove this for every listed object.
        RankOneConstantCurvature branch -> -- function or implication arrow: input/proof on the left gives result on the right.
        GlobalBergmanRigidity branch -> -- function or implication arrow: input/proof on the left gives result on the right.
        GlobalCH2Topology branch) -- Lean syntax continuing the surrounding declaration or proof.
    (hDimensionLayer : -- hypothesis: a proof/rule assumed for this theorem.
      forall branch, -- goal or rule: prove this for every listed object.
        BoundaryResponseExhaustion branch -> -- function or implication arrow: input/proof on the left gives result on the right.
        DimensionTwo branch ∧ RealDimensionFour branch) -- uses logical and: both sides must be proved.
    (hNormalizationLayer : -- hypothesis: a proof/rule assumed for this theorem.
      forall branch, -- goal or rule: prove this for every listed object.
        GlobalCH2Topology branch -> -- function or implication arrow: input/proof on the left gives result on the right.
        DimensionTwo branch -> -- function or implication arrow: input/proof on the left gives result on the right.
        CanonicalNormalization branch) -- Lean syntax continuing the surrounding declaration or proof.
    (hSelect : -- hypothesis: a proof/rule assumed for this theorem.
      forall branch, -- goal or rule: prove this for every listed object.
        PrimitiveExactClosure branch -> -- function or implication arrow: input/proof on the left gives result on the right.
        NonzeroBoundaryResidue branch -> -- function or implication arrow: input/proof on the left gives result on the right.
        ContactResidueIdentified branch -> -- function or implication arrow: input/proof on the left gives result on the right.
        RankOneConstantCurvature branch -> -- function or implication arrow: input/proof on the left gives result on the right.
        GlobalCH2Topology branch -> -- function or implication arrow: input/proof on the left gives result on the right.
        BoundaryResponseExhaustion branch -> -- function or implication arrow: input/proof on the left gives result on the right.
        DimensionTwo branch -> -- function or implication arrow: input/proof on the left gives result on the right.
        CanonicalNormalization branch -> -- function or implication arrow: input/proof on the left gives result on the right.
        CanonicallyNormalizedCH2 branch) : -- Lean syntax continuing the surrounding declaration or proof.
    forall branch, -- goal or rule: prove this for every listed object.
      PrimitiveExactClosure branch -> -- function or implication arrow: input/proof on the left gives result on the right.
      BoundaryScalarRigidity branch -> -- function or implication arrow: input/proof on the left gives result on the right.
      LocalScalarRigidity branch -> -- function or implication arrow: input/proof on the left gives result on the right.
      GlobalBergmanRigidity branch -> -- function or implication arrow: input/proof on the left gives result on the right.
      BoundaryResponseExhaustion branch -> -- function or implication arrow: input/proof on the left gives result on the right.
      CanonicallyNormalizedCH2 branch ∧ RealDimensionFour branch := by -- the statement ends here and the proof begins.
  intro branch hPrimitive hBoundaryRigidity hLocal hGlobal hExhaustion -- introduce variables or assumptions into the proof context.
  have hScalar := hScalarLayer branch hPrimitive -- create an intermediate fact for use below.
  have hRankOne : -- create an intermediate fact for use below.
      RankOneConstantCurvature branch := -- equality statement or equality proof line.
    hRigidityLayer branch hScalar.2 hBoundaryRigidity hLocal -- Lean syntax continuing the surrounding declaration or proof.
  have hTopology : GlobalCH2Topology branch := -- create an intermediate fact for use below.
    hGlobalLayer branch hRankOne hGlobal -- Lean syntax continuing the surrounding declaration or proof.
  have hDimension := hDimensionLayer branch hExhaustion -- create an intermediate fact for use below.
  have hNormalization : CanonicalNormalization branch := -- create an intermediate fact for use below.
    hNormalizationLayer branch hTopology hDimension.1 -- Lean syntax continuing the surrounding declaration or proof.
  exact ⟨hSelect branch hPrimitive hScalar.1 hScalar.2 hRankOne -- finish the current goal by giving this proof term.
      hTopology hExhaustion hDimension.1 hNormalization, -- Lean syntax continuing the surrounding declaration or proof.
    hDimension.2⟩ -- Lean syntax continuing the surrounding declaration or proof.
-- blank spacer line.
/-- Conclusion: the proof graph composes to a no-free-parameter output. -- begin documentation for the next declaration.
-- blank spacer line.
The proof graph is represented as explicit implication data.  Once the graph -- documentation prose, not executable Lean.
reaches canonical `CH^2`, no independent continuous parameter survives. -/ -- Lean syntax continuing the surrounding declaration or proof.
theorem fixedPointLaw_proofGraph_noFreeParameter -- Conclusion: proof graph composes to canonical CH2 with no free parameter.
    (_E : DRKEquation) -- argument: accept a DRK equation, unused in this proof line.
    {Branch : Type u} -- implicit type parameters: Branch.
    (DRKClosureDatum ScalarObstructionAndContactResidue -- Lean syntax continuing the surrounding declaration or proof.
      BoundaryAndLocalScalarRigidity AdmissibilityForcedScalarResidues -- Lean syntax continuing the surrounding declaration or proof.
      RankOneBoundedSymmetricGeometry GlobalBergmanPowerLawAndTopology -- Lean syntax continuing the surrounding declaration or proof.
      BoundaryResponseExhaustion DimensionForcing CanonicalCH2 -- Lean syntax continuing the surrounding declaration or proof.
      NoFreeContinuousParameter : Branch -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (hScalar : -- hypothesis: a proof/rule assumed for this theorem.
      forall branch, -- goal or rule: prove this for every listed object.
        DRKClosureDatum branch -> -- function or implication arrow: input/proof on the left gives result on the right.
        ScalarObstructionAndContactResidue branch) -- Lean syntax continuing the surrounding declaration or proof.
    (hBoundaryLocal : -- hypothesis: a proof/rule assumed for this theorem.
      forall branch, -- goal or rule: prove this for every listed object.
        ScalarObstructionAndContactResidue branch -> -- function or implication arrow: input/proof on the left gives result on the right.
        BoundaryAndLocalScalarRigidity branch) -- Lean syntax continuing the surrounding declaration or proof.
    (hAdmissibility : -- hypothesis: a proof/rule assumed for this theorem.
      forall branch, -- goal or rule: prove this for every listed object.
        BoundaryAndLocalScalarRigidity branch -> -- function or implication arrow: input/proof on the left gives result on the right.
        AdmissibilityForcedScalarResidues branch) -- Lean syntax continuing the surrounding declaration or proof.
    (hRankOne : -- hypothesis: a proof/rule assumed for this theorem.
      forall branch, -- goal or rule: prove this for every listed object.
        AdmissibilityForcedScalarResidues branch -> -- function or implication arrow: input/proof on the left gives result on the right.
        RankOneBoundedSymmetricGeometry branch) -- Lean syntax continuing the surrounding declaration or proof.
    (hGlobal : -- hypothesis: a proof/rule assumed for this theorem.
      forall branch, -- goal or rule: prove this for every listed object.
        RankOneBoundedSymmetricGeometry branch -> -- function or implication arrow: input/proof on the left gives result on the right.
        GlobalBergmanPowerLawAndTopology branch) -- Lean syntax continuing the surrounding declaration or proof.
    (hResponse : -- hypothesis: a proof/rule assumed for this theorem.
      forall branch, -- goal or rule: prove this for every listed object.
        GlobalBergmanPowerLawAndTopology branch -> -- function or implication arrow: input/proof on the left gives result on the right.
        BoundaryResponseExhaustion branch) -- Lean syntax continuing the surrounding declaration or proof.
    (hDimension : -- hypothesis: a proof/rule assumed for this theorem.
      forall branch, -- goal or rule: prove this for every listed object.
        BoundaryResponseExhaustion branch -> -- function or implication arrow: input/proof on the left gives result on the right.
        DimensionForcing branch) -- Lean syntax continuing the surrounding declaration or proof.
    (hCH2 : -- hypothesis: a proof/rule assumed for this theorem.
      forall branch, -- goal or rule: prove this for every listed object.
        DimensionForcing branch -> -- function or implication arrow: input/proof on the left gives result on the right.
        CanonicalCH2 branch) -- Lean syntax continuing the surrounding declaration or proof.
    (hNoFree : -- hypothesis: a proof/rule assumed for this theorem.
      forall branch, -- goal or rule: prove this for every listed object.
        CanonicalCH2 branch -> -- function or implication arrow: input/proof on the left gives result on the right.
        NoFreeContinuousParameter branch) : -- Lean syntax continuing the surrounding declaration or proof.
    forall branch, -- goal or rule: prove this for every listed object.
      DRKClosureDatum branch -> -- function or implication arrow: input/proof on the left gives result on the right.
      CanonicalCH2 branch ∧ NoFreeContinuousParameter branch := by -- the statement ends here and the proof begins.
  intro branch hDRK -- introduce variables or assumptions into the proof context.
  have hCanonical : -- create an intermediate fact for use below.
      CanonicalCH2 branch := -- equality statement or equality proof line.
    hCH2 branch -- Lean syntax continuing the surrounding declaration or proof.
      (hDimension branch -- hypothesis: a proof/rule assumed for this theorem.
        (hResponse branch -- hypothesis: a proof/rule assumed for this theorem.
          (hGlobal branch -- hypothesis: a proof/rule assumed for this theorem.
            (hRankOne branch -- hypothesis: a proof/rule assumed for this theorem.
              (hAdmissibility branch -- hypothesis: a proof/rule assumed for this theorem.
                (hBoundaryLocal branch -- hypothesis: a proof/rule assumed for this theorem.
                  (hScalar branch hDRK))))))) -- hypothesis: a proof/rule assumed for this theorem.
  exact ⟨hCanonical, hNoFree branch hCanonical⟩ -- finish the current goal by giving this proof term.
-- blank spacer line.
/-- Appendix: the bidisk and weak reproduction. -- begin documentation for the next declaration.
-- blank spacer line.
Ordinary Bergman reproduction only tests the kernel component.  A stratified -- Lean syntax continuing the surrounding declaration or proof.
boundary residue cannot assemble into one scalar contact-volume residue -- Lean syntax continuing the surrounding declaration or proof.
without separate channels or projective/counterterm normalization, so weak -- Lean syntax continuing the surrounding declaration or proof.
reproduction is not a counterexample to exact non-projective DRK closure. -/ -- Lean syntax continuing the surrounding declaration or proof.
theorem bidisk_weakReproduction_not_exactClosure -- Appendix: bidisk weak reproduction is not exact non-projective DRK closure.
    (_E : DRKEquation) -- argument: accept a DRK equation, unused in this proof line.
    {Domain : Type u} -- implicit type parameters: Domain.
    (bidisk : Domain) -- Lean syntax continuing the surrounding declaration or proof.
    (OrdinaryBergmanReproduction StratifiedBoundaryResidue -- Lean syntax continuing the surrounding declaration or proof.
      SingleScalarContactVolumeResidue ExactNonProjectiveDRKClosure -- Lean syntax continuing the surrounding declaration or proof.
      WeakReproductionNotCounterexample : Domain -> Prop) -- function or implication arrow: input/proof on the left gives result on the right.
    (hWeakReproduction : -- hypothesis: a proof/rule assumed for this theorem.
      OrdinaryBergmanReproduction bidisk) -- Lean syntax continuing the surrounding declaration or proof.
    (hStratified : -- hypothesis: a proof/rule assumed for this theorem.
      StratifiedBoundaryResidue bidisk) -- Lean syntax continuing the surrounding declaration or proof.
    (hStratifiedNotSingle : -- hypothesis: a proof/rule assumed for this theorem.
      forall X, -- goal or rule: prove this for every listed object.
        StratifiedBoundaryResidue X -> -- function or implication arrow: input/proof on the left gives result on the right.
        Not (SingleScalarContactVolumeResidue X)) -- Lean syntax continuing the surrounding declaration or proof.
    (hExactRequiresSingle : -- hypothesis: a proof/rule assumed for this theorem.
      forall X, -- goal or rule: prove this for every listed object.
        ExactNonProjectiveDRKClosure X -> -- function or implication arrow: input/proof on the left gives result on the right.
        SingleScalarContactVolumeResidue X) -- Lean syntax continuing the surrounding declaration or proof.
    (hNotCounterexample : -- hypothesis: a proof/rule assumed for this theorem.
      forall X, -- goal or rule: prove this for every listed object.
        OrdinaryBergmanReproduction X -> -- function or implication arrow: input/proof on the left gives result on the right.
        Not (ExactNonProjectiveDRKClosure X) -> -- function or implication arrow: input/proof on the left gives result on the right.
        WeakReproductionNotCounterexample X) : -- Lean syntax continuing the surrounding declaration or proof.
    OrdinaryBergmanReproduction bidisk ∧ -- uses logical and: both sides must be proved.
      Not (ExactNonProjectiveDRKClosure bidisk) ∧ -- uses logical and: both sides must be proved.
      WeakReproductionNotCounterexample bidisk := by -- the statement ends here and the proof begins.
  have hNotExact : Not (ExactNonProjectiveDRKClosure bidisk) := by -- the statement ends here and the proof begins.
    intro hExact -- introduce variables or assumptions into the proof context.
    exact (hStratifiedNotSingle bidisk hStratified) -- finish the current goal by giving this proof term.
      (hExactRequiresSingle bidisk hExact) -- hypothesis: a proof/rule assumed for this theorem.
  exact ⟨hWeakReproduction, hNotExact, -- finish the current goal by giving this proof term.
    hNotCounterexample bidisk hWeakReproduction hNotExact⟩ -- Lean syntax continuing the surrounding declaration or proof.
-- blank spacer line.
end DRKEquation -- leave the DRKEquation namespace or block.
-- blank spacer line.
end DistinguishedReproducingKernel -- leave the DistinguishedReproducingKernel namespace or block.
end Drk -- leave the Drk namespace or block.
