import RHPolarPhase

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f p : X} {sign : Bool}
variable {ι : Type} {α : ι} {Y Z : ι → X}
variable {F : (ι → ι → X → Prop) → X → Prop}
variable {R : (X × X) → (X × X) → Prop}

/-- The compact affine chart and the open ball supply their own
    positive diagonals. -/
theorem polar_phase_diagonal (w : rw_marked Q e o f M D P)
    (domain : sign = false → ∀ i, rball Q e o (Y i)) (i : ι) :
    ∃ d, hs_form Q e o sign (e,Y i) (e,Y i) d ∧ ro_positive Q e o d := by
  obtain ⟨d,ii⟩ := hs_total w sign am_unit am_unit (Y i) (Y i)
  refine ⟨d,ii,?_⟩
  cases sign with
  | true => exact compact_positive w ii
  | false => exact (hs_ball w ii).mp (domain rfl i)

/-- The transformed packet has exactly the same phase graph, including
    the case of an undefined phase on an incident edge. No simultaneous
    choice of the factors of the lift is required. -/
theorem polar_phase_transform (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (path : EdgeWord Q e o α α F) (domain : sign = false → ∀ i, rball Q e o (Y i))
    (law : hs_preserves Q e o sign R) (move : ∀ i, ChartPart Q e o R (Y i) (Z i)) :
    PolarPhase Q e o sign (fun i => (e,Y i)) F p ↔
    PolarPhase Q e o sign (fun i => (e,Z i)) F p := by
  have target : sign = false → ∀ i, rball Q e o (Z i) := by
    intro eq i
    cases eq
    obtain ⟨_,hit⟩ := move i
    exact (ball_lift_iff w law hit).mp (domain rfl i)
  refine (polar_phase_cycle (Y:=fun i => (e,Y i)) w pin path
    (polar_phase_diagonal w domain)).trans (Iff.trans ?_
      (polar_phase_cycle (Y:=fun i => (e,Z i)) w pin path (polar_phase_diagonal w target)).symm)
  exact ⟨fun ⟨x,h,g⟩ => ⟨x,(chart_cycle w pin law path move).mp h,g⟩,
    fun ⟨x,h,g⟩ => ⟨x,(chart_cycle w pin law path move).mpr h,g⟩⟩

/-- Three steps read the signed triple product, with the ordered
    numerator 12 · 23 · 31 and the three diagonal factors 11 · 22 · 33. -/
theorem polar_phase_triple (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    {A : ι → X × X}
    (diag : ∀ i, ∃ d, hs_form Q e o sign (A i) (A i) d ∧ ro_positive Q e o d)
    (α β γ : ι) :
    let T := SnocEdge Q e o (SnocEdge Q e o (fun U => U α β) β γ) γ α
    let E (i j : ι) := hs_form Q e o sign (A i) (A j)
    PolarPhase Q e o sign A T p ↔
    ∃ t, CycleTriangle Q e o sign (A α) (A β) (A γ) t ∧ EndpointPhase Q e o t p ∧
      ∃ a b c i j k u v, E α β a ∧ E β γ b ∧ E γ α c ∧ E α α i ∧ E β β j ∧ E γ γ k ∧
        am_mul Q e o a b u ∧ am_mul Q e o i j v ∧ CrossFraction Q e o u c v k t ∧
        ¬ SameRow Q t o := by
  intro T E
  have path : EdgeWord Q e o α α T := triangle_word
  refine (polar_phase_cycle w pin path diag).trans ?_
  constructor
  · rintro ⟨t,h,phase⟩
    have tri := (triangle_cycle (A:=A) (α:=α) (β:=β) (γ:=γ)).mp h
    exact ⟨t,tri,phase,triangle_ratio w tri⟩
  rintro ⟨t,tri,phase,_⟩
  exact ⟨t,(triangle_cycle (A:=A) (α:=α) (β:=β) (γ:=γ)).mpr tri,phase⟩

/-- CDI 55. One recovered frame handles all signed packets, all word
    lengths, all chart images and all triples. -/
def PolarPhaseLaws (Q : X → X → Prop) (e o : X) :=
  ∀ (ι : Type) (Y : ι → X) (sign : Bool),
      let A (i : ι) := (e,Y i)
      let E (i j : ι) := hs_form Q e o sign (A i) (A j)
      (sign = false → ∀ i, rball Q e o (Y i)) →
      (∀ α F, EdgeWord Q e o α α F →
        (Visits e F (fun i j => ¬ E i j o) ↔
          ∃ p, PolarPhase Q e o sign A F p ∧ ∀ q, PolarPhase Q e o sign A F q → q = p) ∧
        (∀ p, PolarPhase Q e o sign A F p ↔
          ∃ x, CycleProduct Q e o sign A F x ∧ EndpointPhase Q e o x p) ∧
        ∀ R (Z : ι → X), hs_preserves Q e o sign R → (∀ i, ChartPart Q e o R (Y i) (Z i)) →
          ∀ p, PolarPhase Q e o sign A F p ↔ PolarPhase Q e o sign (fun i => (e,Z i)) F p) ∧
      ∀ α β γ p,
        let T := SnocEdge Q e o (SnocEdge Q e o (fun U => U α β) β γ) γ α
        PolarPhase Q e o sign A T p ↔
        ∃ t, CycleTriangle Q e o sign (A α) (A β) (A γ) t ∧ EndpointPhase Q e o t p ∧
          ∃ a b c i j k u v, E α β a ∧ E β γ b ∧ E γ α c ∧ E α α i ∧ E β β j ∧ E γ γ k ∧
            am_mul Q e o a b u ∧ am_mul Q e o i j v ∧ CrossFraction Q e o u c v k t ∧
            ¬ SameRow Q t o

theorem polar_phase_laws (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e) :
    PolarPhaseLaws Q e o := by
  unfold PolarPhaseLaws
  intro ι Y sign A E domain
  have diag : ∀ i, ∃ d, E i i d ∧ ro_positive Q e o d := polar_phase_diagonal w domain
  refine ⟨?_,fun α β γ _ => polar_phase_triple (A:=A) w pin diag α β γ⟩
  intro α F path
  exact ⟨polar_phase_domain (Y:=A) w pin path diag,fun _ => polar_phase_cycle (Y:=A) w pin path diag,
    fun _ _ law move _ => polar_phase_transform w pin path domain law move⟩

theorem polar_phase_return (h : Concise.ContactInput.datum Q) :
    ∃ e o K L, rax_solution Q e K L ∧ Origin Q o ∧ hs_member K L (PolarPhaseLaws Q e o) := by
  obtain ⟨e,K,L,s,pin⟩ := hs_exact_criterion.mp h
  obtain ⟨o,_,_,_,_,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  exact ⟨e,o,K,L,s,ra_origin w,(hs_member_rule s _).mp (polar_phase_laws w pin)⟩

#print axioms polar_phase_diagonal
#print axioms polar_phase_transform
#print axioms polar_phase_triple
#print axioms PolarPhaseLaws
#print axioms polar_phase_laws
#print axioms polar_phase_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
