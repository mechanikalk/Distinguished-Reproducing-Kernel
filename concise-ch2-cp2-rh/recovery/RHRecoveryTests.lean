import RHShearCriterion
import RHBlankClosure
import RHCancelCriterion

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W : X → X → Prop}

/-- The two-step coverage of a direction is forced by returning
    the cell and its readings. No change of coordinates is specified. -/
theorem recovery_axis (cells : (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a)) :
    ∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a := by
  obtain ⟨sym,loop,whole⟩ := self_return_iff.mp cells
  have run := ((raw_whole sym loop).mp whole).1
  intro a
  constructor
  · intro ea
    rcases repeat_roots sym loop run a (frame_direction.mp ea) with blank|⟨H,G,u,p,eu,ua⟩
    · exact .inl blank
    exact .inr ⟨H,G,u,repeat_paired.mpr p,eu,ua⟩
  rintro (blank|⟨H,G,u,p,eu,ua⟩)
  · exact .inr (fun ⟨t,_,at'⟩ => blank t at')
  exact (p.1.2.2 ua e).mp ((p.1.2.2 eu e).mp (.inl (fun _ => Iff.rfl)))

/-- At the same two contacts, the local comparison rule actually
    is a perpendicular motion. Its inverse is three forward steps.
    No search for an extension to a global transformation is needed. -/
theorem recovery_motion (cells : (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a))
    (ff : Q f f) (step : (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v))
    (point : (∀ k x, (Contact.A Q k x ∧ Contact.Agree Q k x k) ↔
      ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u)) :
    hs_perp_motion Q (TestAt Q f e) ∧ TestAt Q f e f e ∧
    (∀ x y, TestAt Q f e x y ↔
      ∃ z u, TestAt Q f e y z ∧ TestAt Q f e z u ∧ TestAt Q f e u x) ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    DirectionTests Q e := by
  obtain ⟨sym,loop,_⟩ := self_return_iff.mp cells
  have roots := recovery_axis cells
  have share := blank_restrict point
  have small := blank_pre share
  obtain ⟨_,o,zero⟩ := blank_start sym loop roots step small
  obtain ⟨rot,across⟩ := blank_motion sym loop ff roots step small
  exact ⟨rot,across,blank_inverse sym loop ff roots step small,blank_point zero share,
    blank_recover ⟨sym,loop,roots,f,ff,step,share⟩⟩

/-- Characterize normalized solutions by three comparison laws.
    The relations LocalStep and TestAt are fixed formulas on Q. -/
theorem recovery_tests :
    (Q e e ∧ ∃ K L, rax_solution Q e K L) ↔
    (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    ∃ f, Q f f ∧
    (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) ∧
    (∀ k x, (Contact.A Q k x ∧ Contact.Agree Q k x k) ↔
      ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u) := by
  constructor
  · rintro ⟨loop,K,L,s⟩
    obtain ⟨sym,_,roots,f,ff,step,share⟩ := blank_criterion.mp ⟨loop,K,L,s⟩
    obtain ⟨o,f',M,D,P,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
    exact ⟨(shear_supply w loop).1,f,ff,step,blank_complete sym loop ff roots step share⟩
  rintro ⟨cells,f,ff,step,point⟩
  exact contact_direction_iff.mp (recovery_motion cells ff step point).2.2.2.2

#print axioms recovery_axis
#print axioms recovery_motion
#print axioms recovery_tests
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
