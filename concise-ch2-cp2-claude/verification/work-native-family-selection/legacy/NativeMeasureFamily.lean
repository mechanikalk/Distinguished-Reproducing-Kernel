import NativeMeasureRealKernel
import NativeMeasureQuaternionRule
import NativeMeasureOctonionReturn
import NativeChartJointSelection
import NativeFourFamilySearch

/-! Comparison at the original admission boundary. The three convolution
exclusions use native sampling obstructions. The normalized complex branch
compares each ordered pair, on each sign, before passing to existence.
Only the candidate survival predicate is compared across sampling models. -/
noncomputable section
set_option maxHeartbeats 2400000
namespace Concise.NativeMeasureFamily
open Drk.FPL MeasureTheory
open FourFamilySelection (Reproduces quaternionicProposal)
open NativeChartComparison (readVec liftVec read_lift read_generator read_kernel
  unit_iff trace_iff OriginalSelected original_joint_iff selected_readout_iff)
open NativeFourFamilySearch (Candidate Search Normalized)
open CommutatorSelection (tangentGenerator)
open KernelJetCarrier (kernel)
universe u v

section Integral
variable {Ω : Type u} {State : Type v} [MeasurableSpace Ω]

theorem real_no_reproduction (n : ℕ) (hn : 1≤n) (μ : Measure Ω)
    (label : Ω → Fin (n+1) → ℝ) :
    ¬ Reproduces (RealHomogeneousPowerObstruction.ambientKernel (n+1))
      (fun a b => a*b) μ label :=
  NativeMeasure.real_no_reproduction n hn μ label

theorem quaternionic_no_reproduction (d : ℕ) (hd : 2≤d) (μ : Measure Ω)
    (label : Ω → Fin d → Quaternion ℝ) :
    ¬ Reproduces QuaternionicCompactFrameRestriction.ambientKernel
      (fun a b => a*b) μ label :=
  fun h => NativeMeasureQuaternion.no_homogeneous_reproduction μ label (by simpa using hd)
    (fun a b => (h a b).1) (fun a b => (h a b).2)

theorem octonionic_no_reproduction (μ : Measure Ω)
    (label : Ω → OctonionicBoundaryObstruction.Horizontal) :
    ¬ Reproduces OctonionicWeightedCubicMeasure.kernel
      OctonionicBoundaryObstruction.octMul μ label :=
  fun h => NativeMeasureOctonion.no_positive_reproduction μ label
    (fun a b => (h a b).1) (fun a b => (h a b).2)

theorem real_admitted_empty (n : ℕ) (hn : 1≤n) (μ : Measure Ω)
    (label : Ω → Fin (n+1) → ℝ)
    (kernelIn : State → (Fin (n+1) → ℝ) → (Fin (n+1) → ℝ) → ℝ)
    (extra : State → Prop) (next : State → State)
    (D : (RealHomogeneousPowerReturn.proposal (n+1) (0 : Fin (n+1))
      μ label kernelIn extra next).AdmittedDomain) :
    ∀ s, ¬ D.admitted s :=
  NativeMeasure.real_admitted_empty n hn μ label kernelIn extra next D

theorem quaternionic_admitted_empty (d : ℕ) (hd : 2≤d) (μ : Measure Ω)
    (label : Ω → Fin d → Quaternion ℝ)
    (kernelIn : State → (Fin d → Quaternion ℝ) → (Fin d → Quaternion ℝ) → Quaternion ℝ)
    (extra : State → Prop) (next : State → State)
    (D : (quaternionicProposal d hd μ label kernelIn extra next).AdmittedDomain) :
    ∀ s, ¬ D.admitted s := by
  letI : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
  intro s hs
  obtain ⟨p,hp,hout⟩ := D.prior hs
  exact NativeMeasureQuaternion.no_transition μ label kernelIn extra next
    (by simpa using hd) D p s ⟨hp,hout,hs⟩

theorem octonionic_admitted_empty (μ : Measure Ω)
    (label : Ω → OctonionicBoundaryObstruction.Horizontal)
    (kernelIn : State → OctonionicBoundaryObstruction.Horizontal →
      OctonionicBoundaryObstruction.Horizontal → OctonionicBoundaryObstruction.Horizontal)
    (extra : State → Prop) (next : State → State)
    (D : (OctonionicConvolutionReturn.compactProposal
      μ label kernelIn extra next).AdmittedDomain) :
    ∀ s, ¬ D.admitted s :=
  NativeMeasureOctonion.compact_admitted_empty μ label kernelIn extra next D

end Integral

section Complex
variable {m : Nat}

def GlobalSelected (face : Bool) (u v : GlobalReturnSelection.Coordinate m) : Prop :=
  (∑ i, Complex.normSq (u i))=1 ∧ (tangentGenerator u v).trace=0 ∧
    ∃ (S : Type) (K : S → GlobalReturnSelection.Kernel m)
      (extra : S → Prop) (next : S → S)
      (D : (GlobalReturnSelection.proposal face m u v K extra next).AdmittedDomain),
        ∃ s, D.admitted s

theorem global_selected_iff (face : Bool) (u v : NativeSelection.Vec m) :
    GlobalSelected face (readVec u) (readVec v) ↔ NativeSelection.Selected face u v := by
  unfold GlobalSelected NativeSelection.Selected
  rw [unit_iff,trace_iff]
  constructor
  · rintro ⟨hu,ht,S,K,extra,next,D,s,hs⟩
    obtain ⟨p,hp,hout⟩ := D.prior hs
    have hk : K p=kernel face (m+1) := (D.carries hp).1
    have he : GlobalReturnSelection.returnedKernel m (readVec u) (readVec v) K p=
        kernel face (m+1) := congrArg Prod.fst (Option.some.inj hout)
    have hr : NativeSelection.Returns face u v := by
      intro x y _ _
      apply NativeCauchyComplexEquivalence.readout_injective
      rw [read_kernel,read_kernel,read_generator,read_generator]
      simpa only [GlobalReturnSelection.returnedKernel,hk] using
        congrFun (congrFun he (readVec x)) (readVec y)
    refine ⟨hu,ht,?_⟩
    have hm := NativeSelection.dimension_of_return face u v
      ((unit_iff _).mpr hu) ((trace_iff _ _).mpr ht) hr
    subst m
    exact NativeSelection.admits_of_isometry u v (NativeSelection.global_isometry hr) face
  · rintro ⟨hu,ht,ha⟩
    refine ⟨hu,ht,?_⟩
    have hr := ((NativeSelection.admits_iff face u v).mp ha).2
    have hm := NativeSelection.dimension_of_return face u v
      ((unit_iff _).mpr hu) ((trace_iff _ _).mpr ht) hr
    subst m
    let K : Unit → GlobalReturnSelection.Kernel 2 := fun _ => kernel face (2+1)
    have he : GlobalReturnSelection.returnedKernel 2 (readVec u) (readVec v) K () =
        kernel face (2+1) := by
      funext x y
      have hk : NativeSelection.kernel face (NativeSelection.generator u v (liftVec x))
          (NativeSelection.generator u v (liftVec y)) =
          NativeSelection.kernel face (liftVec x) (liftVec y) := by
        unfold NativeSelection.kernel
        rw [NativeSelection.global_isometry hr]
      have ht' := congrArg NativeCauchyComplexEquivalence.readout hk
      rw [read_kernel,read_kernel,read_generator,read_generator,read_lift,read_lift] at ht'
      exact ht'
    let D : (GlobalReturnSelection.proposal face 2 (readVec u) (readVec v)
        K (fun _ => True) id).AdmittedDomain := {
      admitted := fun _ => True
      wellDefined := fun _ => ⟨_,rfl⟩
      carries := fun _ => ⟨rfl,trivial⟩
      prior := fun _ => ⟨(),trivial,congrArg some (Prod.ext he rfl)⟩ }
    exact ⟨Unit,K,_,_,D,(),trivial⟩

theorem global_chart_iff (face : Bool) (u v : ChartAdmission.Coordinate m) :
    GlobalSelected face u v ↔ OriginalSelected face u v := by
  have h := (global_selected_iff face (liftVec u) (liftVec v)).trans
    (selected_readout_iff face (liftVec u) (liftVec v))
  rwa [read_lift,read_lift] at h

theorem complex_admission_iff (face : Bool) (m : ℕ) :
    (∃ (State : Type) (u v : GlobalReturnSelection.Coordinate m)
      (kernelIn : State → GlobalReturnSelection.Kernel m)
      (extra : State → Prop) (next : State → State)
      (D : (GlobalReturnSelection.proposal face m u v kernelIn extra next).AdmittedDomain),
        (∑ i, Complex.normSq (u i))=1 ∧ (tangentGenerator u v).trace=0 ∧
        ∃ s, D.admitted s) ↔ m=2 := by
  rw [← NativeSelection.admission_iff_two face m]
  constructor
  · rintro ⟨S,u,v,K,extra,next,D,hu,ht,s,hs⟩
    have h : GlobalSelected face u v := ⟨hu,ht,S,K,extra,next,D,s,hs⟩
    exact ⟨liftVec u,liftVec v,(global_selected_iff face _ _).mp
      (by rw [read_lift,read_lift]; exact h)⟩
  · rintro ⟨u,v,h⟩
    obtain ⟨hu,ht,S,K,extra,next,D,s,hs⟩ := (global_selected_iff face u v).mpr h
    exact ⟨S,readVec u,readVec v,K,extra,next,D,hu,ht,s,hs⟩

theorem chart_normalized_iff (m : Nat) :
    (∃ u v : ChartAdmission.Coordinate m, ∀ face, OriginalSelected face u v) ↔ Normalized m := by
  constructor
  · rintro ⟨u,v,h⟩
    exact ⟨liftVec u,liftVec v,(original_joint_iff u v).mp h⟩
  · rintro ⟨u,v,h⟩
    exact ⟨readVec u,readVec v,fun face => (selected_readout_iff face u v).mp (h face)⟩

end Complex

/-- Measure and whole-state universes are independent. The complex condition
uses the same ordered pair on the two original typed charts. -/
def OriginalSearch : Candidate → Prop
  | .real n => ∃ (Ω : Type u) (M : MeasurableSpace Ω), letI := M
      ∃ (μ : Measure Ω) (label : Ω → Fin (n+2) → ℝ)
        (T : Type v) (K : T → (Fin (n+2) → ℝ) → (Fin (n+2) → ℝ) → ℝ)
        (e : T → Prop) (next : T → T)
        (D : (RealHomogeneousPowerReturn.proposal (n+2) (0 : Fin (n+2))
          μ label K e next).AdmittedDomain), ∃ s, D.admitted s
  | .complex m => ∃ u v : ChartAdmission.Coordinate m, ∀ face, OriginalSelected face u v
  | .quaternionic n => ∃ (Ω : Type u) (M : MeasurableSpace Ω), letI := M
      ∃ (μ : Measure Ω) (label : Ω → Fin (n+2) → Quaternion ℝ)
        (T : Type v) (K : T → (Fin (n+2) → Quaternion ℝ) → (Fin (n+2) → Quaternion ℝ) → Quaternion ℝ)
        (e : T → Prop) (next : T → T)
        (D : (quaternionicProposal (n+2) (by omega) μ label K e next).AdmittedDomain),
          ∃ s, D.admitted s
  | .octonionic => ∃ (Ω : Type u) (M : MeasurableSpace Ω), letI := M
      ∃ (μ : Measure Ω) (label : Ω → OctonionicBoundaryObstruction.Horizontal)
        (T : Type v) (K : T → OctonionicBoundaryObstruction.Horizontal →
          OctonionicBoundaryObstruction.Horizontal → OctonionicBoundaryObstruction.Horizontal)
        (e : T → Prop) (next : T → T)
        (D : (OctonionicConvolutionReturn.compactProposal μ label K e next).AdmittedDomain),
          ∃ s, D.admitted s

theorem original_search_iff (c : Candidate) :
    OriginalSearch.{u,v} c ↔ Search.{u} Normalized c := by
  cases c with
  | real n =>
    constructor
    · rintro ⟨Ω,M,μ,label,T,K,e,next,D,s,hs⟩
      exact False.elim (real_admitted_empty (n+1) (by omega) μ label K e next D s hs)
    · intro h
      have he := (NativeFourFamilySearch.normalized_selection _).mp h
      cases he
  | quaternionic n =>
    constructor
    · rintro ⟨Ω,M,μ,label,T,K,e,next,D,s,hs⟩
      exact False.elim (quaternionic_admitted_empty (n+2) (by omega) μ label K e next D s hs)
    · intro h
      have he := (NativeFourFamilySearch.normalized_selection _).mp h
      cases he
  | octonionic =>
    constructor
    · rintro ⟨Ω,M,μ,label,T,K,e,next,D,s,hs⟩
      exact False.elim (octonionic_admitted_empty μ label K e next D s hs)
    · intro h
      have he := (NativeFourFamilySearch.normalized_selection _).mp h
      cases he
  | complex m => exact chart_normalized_iff m

theorem original_survivor (c : Candidate) : OriginalSearch.{u,v} c ↔ c=.complex 2 :=
  (original_search_iff c).trans (NativeFourFamilySearch.normalized_selection c)

end Concise.NativeMeasureFamily
