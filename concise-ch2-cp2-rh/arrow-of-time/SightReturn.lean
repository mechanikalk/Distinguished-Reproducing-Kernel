import SightViews
import SightLoss

/-! Readback and loss in one solution. Proofs from 9fc26aff1. -/

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 14000

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

-- observability/SightReturn.lean
section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}

/-- Either entire table determines every original contact and restores
    the same unit and both graphs. -/
def FullReadback (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop) : Prop :=
  ∀ F : X → X → X → Prop, F = K ∨ F = L →
    let R := ContactLevel (Links F)
    (∀ x y, Q x y ↔ R x y) ∧ R e e ∧ rax_solution R e K L ∧
    (∃ x y, R x y) ∧
    (∀ x k t, R k t ↔ ∃ o d z, Origin R o ∧
      ActiveLink R x k d o ∧ ActiveLink R d o x z ∧ R t z) ∧
    (∀ e x, R e e → Contact.A R e x → ∃ T, (SameViews R T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews R S → ∀ a, Contact.A R e a →
        (S x a ↔ ReadThrough R T (ReadThrough R S T) e a))

theorem sight_readback (sol : rax_solution Q e K L) (ee : Q e e) :
    FullReadback Q e K L := by
  intro F side R
  have both : rax_solution (Links F) e K L := by
    rcases side with eq|eq
    · exact eq.symm ▸ (hs_both_inputs sol).1
    exact eq.symm ▸ (hs_both_inputs sol).2
  obtain ⟨loop,again⟩ := axisread_level both
  exact ⟨fun x y => (unitrow_readback sol ee x y).trans (unitrow_readback again loop x y).symm,
    loop,again,polar_recover again loop⟩

/-- One solution, one origin, and the same probes in every clause.
    Existence of the pairing and both changes of scale is part of the result. -/
def SightLaws (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  ViewLaws Q ∧ FullReadback Q e K L ∧
  (∀ x y, ∃ a k l, ap_value Q e o x y a ∧ K x y k ∧ L x y l) ∧
  (∀ x y a k l, ap_value Q e o x y a → K x y k → L x y l →
    ∃ n h, IntrinsicSum Q a n o ∧ ac_recip Q e o h l ∧ SightBalance Q e o a n k h) ∧
  (∀ x, ∃ p, IntrinsicSum Q x x p) ∧ (∀ p, ∃ x, IntrinsicSum Q x x p) ∧
  (∀ x u p q, IntrinsicSum Q x x p → IntrinsicSum Q u u q →
    (SameRow Q x u ↔ SameRow Q p q)) ∧
  (∀ x y u v p q a b, ap_value Q e o x y a → ap_value Q e o u v b →
    IntrinsicSum Q x x p → IntrinsicSum Q u u q →
    (SameRow Q a b ↔ SameCell K L x y u v ∧ SameCell K L p y q v)) ∧
  (∀ A, DoubleFact Q e o K L A ↔ ScalarFact Q e A) ∧ CellLoss Q e o K L

/-- Work at the same origin as the paired iteration, including when
    more than one name represents the blank. -/
theorem sight_at_origin (views : ViewLaws Q) (ee : Q e e) (sol : rax_solution Q e K L)
    (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    SightLaws Q e o K L := by
  obtain ⟨dbl,half,cancel⟩ := sight_scale w
  refine ⟨views,sight_readback sol ee,?_,fun _ _ _ _ _ => sight_cubic w kc lc,dbl,half,cancel,
    fun _ _ _ _ _ _ _ _ => sight_two w kc lc,sight_double_fact w kc lc,sight_loss w kc lc⟩
  intro x y
  obtain ⟨a,xy,_⟩ := ap_total w x y
  obtain ⟨⟨k,xk,_⟩,l,xl,_⟩ := ac_total w x y
  exact ⟨a,k,l,xy,(kc _ _ _).mpr xk,(lc _ _ _).mpr xl⟩

/-- Transfer the tests to any solution on that contact table at this unit. -/
theorem sight_solution (views : ViewLaws Q) (ee : Q e e) (sol : rax_solution Q e K L) :
    ∃ o, Origin Q o ∧ SightLaws Q e o K L := by
  obtain ⟨o,f,M,D,P,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  exact ⟨o,ra_origin w,sight_at_origin views ee sol w kc lc⟩

/-- The locked return equalities imply strict loss at one observation,
    reversibility of the scale change, and full contact recovery. -/
theorem sight_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      SightLaws Q e o K L ∧ hs_member K L (SightLaws Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,origin,result⟩ := sight_solution (sight_views given) ee sol
  exact ⟨o,_,_,origin,sol,result,(hs_member_rule sol _).mp result⟩

end

-- observability/SightModel.lean
section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}

/-- A closed model, via the same locked theorem. Only this last theorem
    uses the concrete tower in polar_closed. -/
theorem sight_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop),
      Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧ SightLaws Q e o K L ∧
        hs_member K L (SightLaws Q e o K L) := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,origin,s,laws,record⟩ := (sight_return (polar_recover sol ee)).2 e ee
  exact ⟨X,Q,e,o,K,L,ee,origin,s,laws,record⟩

end

#print axioms sight_return
#print axioms sight_model

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
