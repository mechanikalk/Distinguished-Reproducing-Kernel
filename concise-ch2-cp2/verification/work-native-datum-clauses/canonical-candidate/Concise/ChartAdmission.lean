import Concise.FourFamilySelection

/-!
# Admission for the actual compact chart and noncompact ball

Kernel arguments are typed chart points. The computed action pulls back the
state's own kernel only when the same tangent generator maps those points
into the chart; otherwise it has no technical value. Chart preservation is
therefore a definedness guard, not an added assumption of the selection result.

An admitted predecessor yields exact return on this chart, hence dimension two
under the explicit unit-anchor and trace conditions. Conversely the existing
dimension-two construction supplies an actual event; that event derives
unitarity and therefore chart preservation. Restricting its domain retains the
whole state type, arbitrary content, extra predicate, successor and admission.
This is an equivalence for this specified pair-generator action, not a coverage
theorem for arbitrary DRK actions or a construction of global CP² topology.
-/

noncomputable section
namespace Concise.ChartAdmission

open Drk Drk.DRK Drk.FPL
open FourFamilySelection KernelJetCarrier CommutatorSelection
open scoped BigOperators

abbrev Coordinate (m : Nat) := Fin m → ℂ
abbrev ChartPoint (compact : Bool) (m : Nat) := {z : Coordinate m // ChartDomain compact z}
abbrev ChartKernel (compact : Bool) (m : Nat) := ChartPoint compact m → ChartPoint compact m → ℂ

def origin (compact : Bool) (m : Nat) : ChartPoint compact m :=
  ⟨0, Or.inr (by simp)⟩

/-- Restrict an existing scalar kernel to valid chart arguments. -/
def restrictKernel (compact : Bool) (m : Nat) (K : GlobalReturnSelection.Kernel m) :
    ChartKernel compact m := fun z w => K z.val w.val

def canonical (compact : Bool) (m : Nat) : ChartKernel compact m :=
  restrictKernel compact m (kernel compact (m + 1))

theorem canonical_nonzero (compact : Bool) (m : Nat) : canonical compact m ≠ 0 := by
  intro h
  have he := congrFun (congrFun h (origin compact m)) (origin compact m)
  cases compact <;> norm_num [canonical, restrictKernel, origin, kernel, overlap] at he

/-- Exactly the condition needed for the typed pullback to have a value. -/
def MapsChart (compact : Bool) (m : Nat) (R : Matrix (Fin m) (Fin m) ℂ) : Prop :=
  ∀ z, ChartDomain compact z → ChartDomain compact (R.mulVec z)

def chartMap (compact : Bool) (m : Nat) (R : Matrix (Fin m) (Fin m) ℂ)
    (h : MapsChart compact m R) (z : ChartPoint compact m) : ChartPoint compact m :=
  ⟨R.mulVec z.val, h z.val z.property⟩

def returnedKernel (compact : Bool) (m : Nat) (u v : Coordinate m)
    {State : Type*} (kernelIn : State → ChartKernel compact m)
    (h : MapsChart compact m (tangentGenerator u v)) (s : State) : ChartKernel compact m :=
  fun z w => kernelIn s (chartMap compact m (tangentGenerator u v) h z)
    (chartMap compact m (tangentGenerator u v) h w)

/-- The first output is computed from the actual internal kernel. The guard
only makes its chart arguments well-typed; it does not impose exact return. -/
def proposal (compact : Bool) (m : Nat) (u v : Coordinate m)
    {State : Type*} (kernelIn : State → ChartKernel compact m)
    (extra : State → Prop) (next : State → State) : ClosureProposal (ChartKernel compact m) State := by
  classical
  exact {
    kernel := canonical compact m
    kernel_ne_zero := canonical_nonzero compact m
    properlyCarries := fun k s => kernelIn s = k ∧ extra s
    action := fun s => if h : MapsChart compact m (tangentGenerator u v)
      then some (returnedKernel compact m u v kernelIn h s, next s) else none }

theorem wellDefined_iff (compact : Bool) (m : Nat) (u v : Coordinate m)
    {State : Type*} (kernelIn : State → ChartKernel compact m)
    (extra : State → Prop) (next : State → State) (s : State) :
    (proposal compact m u v kernelIn extra next).WellDefined s ↔
      MapsChart compact m (tangentGenerator u v) := by
  classical
  by_cases h : MapsChart compact m (tangentGenerator u v) <;>
    simp [ClosureProposal.WellDefined, proposal, h]

/-- Literal return is read from the computed first output of one carried
event, using only typed chart evaluations. -/
theorem chart_return_of_exact_event (compact : Bool) (m : Nat) (u v : Coordinate m)
    {State : Type*} (kernelIn : State → ChartKernel compact m)
    (extra : State → Prop) (next : State → State) {s t : State}
    (hcarry : kernelIn s = canonical compact m)
    (hout : (proposal compact m u v kernelIn extra next).ExactReturn s t) :
    ChartReturn compact m (tangentGenerator u v) := by
  have hmap := (wellDefined_iff compact m u v kernelIn extra next s).1
    ((proposal compact m u v kernelIn extra next).exactReturn_wellDefined hout)
  have hp : (returnedKernel compact m u v kernelIn hmap s, next s) =
      (canonical compact m, t) := by
    apply Option.some.inj
    simpa only [ClosureProposal.ExactReturn, proposal, dif_pos hmap] using hout
  have hk := congrArg Prod.fst hp
  intro z w hz hw _ _
  have he := congrFun (congrFun hk ⟨z, hz⟩) ⟨w, hw⟩
  simpa only [returnedKernel, hcarry, canonical, restrictKernel, chartMap] using he

/-- The prior-production clause alone supplies the required carried event. -/
theorem dimension_two_of_admitted (compact : Bool) (m : Nat) (u v : Coordinate m)
    {State : Type*} (kernelIn : State → ChartKernel compact m)
    (extra : State → Prop) (next : State → State)
    (D : (proposal compact m u v kernelIn extra next).AdmittedDomain)
    {s : State} (hs : D.admitted s) (hu : ∑ i, Complex.normSq (u i) = 1)
    (htrace : (tangentGenerator u v).trace = 0) : m = 2 := by
  obtain ⟨p, hp, hout⟩ := D.prior hs
  exact dimension_two_of_chart_return compact m u v hu htrace
    (chart_return_of_exact_event compact m u v kernelIn extra next (D.carries hp).1 hout)

/-- The norm used by the noncompact chart is recovered from the actual
Hermitian pairing, then preserved by the derived unitary equation. -/
theorem normSq_sum_of_unitary (m : Nat) (R : Matrix (Fin m) (Fin m) ℂ)
    (hR : R.conjTranspose * R = 1) (z : Coordinate m) :
    ∑ i, Complex.normSq ((R.mulVec z) i) = ∑ i, Complex.normSq (z i) := by
  have ht := KernelSectionTransport.overlap_adjoint R.conjTranspose z (R.mulVec z)
  have hov : overlap (R.mulVec z) (R.mulVec z) = overlap z z := by
    simpa only [Matrix.conjTranspose_conjTranspose, Matrix.mulVec_mulVec, hR,
      Matrix.one_mulVec] using ht
  simpa [overlap, Complex.mul_re, Complex.normSq_apply] using congrArg Complex.re hov

theorem mapsChart_of_unitary (compact : Bool) (m : Nat)
    (R : Matrix (Fin m) (Fin m) ℂ) (hR : R.conjTranspose * R = 1) : MapsChart compact m R := by
  intro z hz
  rcases hz with hcompact | hball
  · exact Or.inl hcompact
  · exact Or.inr (by rw [normSq_sum_of_unitary m R hR z]; exact hball)

/-- Restriction transports an actual global event, including its original
successor, once the independently established map has valid chart values. -/
theorem restrict_exact_event (compact : Bool) (m : Nat) (u v : Coordinate m)
    {State : Type*} (kernelIn : State → GlobalReturnSelection.Kernel m)
    (extra : State → Prop) (next : State → State)
    (hmap : MapsChart compact m (tangentGenerator u v)) {s t : State}
    (hout : (GlobalReturnSelection.proposal compact m u v kernelIn extra next).ExactReturn s t) :
    (proposal compact m u v (fun s => restrictKernel compact m (kernelIn s)) extra next).ExactReturn s t := by
  have hp : (GlobalReturnSelection.returnedKernel m u v kernelIn s, next s) =
      (kernel compact (m + 1), t) := Option.some.inj hout
  have he := congrArg (fun output : GlobalReturnSelection.Kernel m × State =>
    some (restrictKernel compact m output.1, output.2)) hp
  simpa only [ClosureProposal.ExactReturn, proposal, dif_pos hmap,
    returnedKernel, restrictKernel, chartMap, GlobalReturnSelection.returnedKernel,
    canonical] using he

/-- The full original admitted set survives restriction, along with its
carried kernel field, extra predicate, whole state and actual successor. -/
def restrictDomain (compact : Bool) (m : Nat) (u v : Coordinate m)
    {State : Type*} (kernelIn : State → GlobalReturnSelection.Kernel m)
    (extra : State → Prop) (next : State → State)
    (hmap : MapsChart compact m (tangentGenerator u v))
    (D : (GlobalReturnSelection.proposal compact m u v kernelIn extra next).AdmittedDomain) :
    (proposal compact m u v (fun s => restrictKernel compact m (kernelIn s)) extra next).AdmittedDomain where
  admitted := D.admitted
  wellDefined := fun {s} _ => (wellDefined_iff compact m u v _ extra next s).2 hmap
  carries := fun hs =>
    ⟨congrArg (restrictKernel compact m) (D.carries hs).1, (D.carries hs).2⟩
  prior := fun hs => by
    obtain ⟨p, hp, hout⟩ := D.prior hs
    exact ⟨p, hp, restrict_exact_event compact m u v kernelIn extra next hmap hout⟩

theorem restrict_branch (compact : Bool) (m : Nat) (u v : Coordinate m)
    {State : Type*} (kernelIn : State → GlobalReturnSelection.Kernel m)
    (extra : State → Prop) (next : State → State)
    (hmap : MapsChart compact m (tangentGenerator u v))
    (D : (GlobalReturnSelection.proposal compact m u v kernelIn extra next).AdmittedDomain)
    (B : D.ReproductiveBranch) :
    (restrictDomain compact m u v kernelIn extra next hmap D).ReproductiveBranch := by
  refine ⟨B.nonempty, ?_⟩
  intro s hs
  obtain ⟨t, ht⟩ := B.continues hs
  exact ⟨t, ht.1, restrict_exact_event compact m u v kernelIn extra next hmap ht.2.1, ht.2.2⟩

/-- Exact nonempty-admission equivalence on the literal compact chart or open
ball. No chart-preservation, unitary, return, or admission witness is assumed
by the backward direction; all come from the constructed dimension-two model. -/
theorem complex_chart_admission_iff (compact : Bool) (m : Nat) :
    (∃ (State : Type) (u v : Coordinate m)
      (kernelIn : State → ChartKernel compact m) (extra : State → Prop) (next : State → State)
      (D : (proposal compact m u v kernelIn extra next).AdmittedDomain),
        (∑ i, Complex.normSq (u i) = 1) ∧ (tangentGenerator u v).trace = 0 ∧
          ∃ s, D.admitted s) ↔ m = 2 := by
  constructor
  · rintro ⟨State, u, v, kernelIn, extra, next, D, hu, htrace, s, hs⟩
    exact dimension_two_of_admitted compact m u v kernelIn extra next D hs hu htrace
  · intro hm
    obtain ⟨State, u, v, kernelIn, extra, next, D, hu, htrace, s, hs⟩ :=
      (FourFamilySelection.complex_admission_iff compact m).2 hm
    obtain ⟨p, hp, hout⟩ := D.prior hs
    have hU := ActualGeneratedCarrier.unitary_of_actual_output compact m u v kernelIn extra next
      (D.carries hp).1 hout
    have hmap := mapsChart_of_unitary compact m (tangentGenerator u v) hU
    exact ⟨State, u, v, (fun t => restrictKernel compact m (kernelIn t)), extra, next,
      restrictDomain compact m u v kernelIn extra next hmap D, hu, htrace, s, hs⟩

end Concise.ChartAdmission
