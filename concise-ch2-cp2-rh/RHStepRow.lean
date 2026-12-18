import RHBlankCriterion

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}


/-- Two rows which agree at the marks admit the same unit diagrams. -/
theorem step_input (ex : Contact.Agree Q e x y) (fx : Contact.Agree Q f x y)
    (h : LocalStep Q e f x u) : LocalStep Q e f y u := by
  obtain ⟨d,de,df,xu,a,b,c,w,ea,xa,fb,ab,ce,bc,ew,wc,uw⟩ := h
  exact ⟨d,de,df,fun t ft => (fx t ft).symm.trans (xu t ft),
    a,b,c,w,ea,fun t et => (ex t et).symm.trans (xa t et),fb,ab,ce,bc,ew,wc,uw⟩

theorem step_output (h : LocalStep Q e f x u) (row : Contact.Row Q u v) :
    LocalStep Q e f x v := by
  obtain ⟨d,de,df,xu,a,b,c,w,ea,xa,fb,ab,ce,bc,ew,wc,uw⟩ := h
  exact ⟨d,de,df,fun t ft => (xu t ft).trans (row t),
    a,b,c,w,ea,xa,fb,ab,ce,bc,ew,wc,fun t et => (row t).symm.trans (uw t et)⟩

theorem step_total (rows : ∀ x y, Contact.Row Q x y ↔
      ∃ u, LocalStep Q e f x u ∧ LocalStep Q e f y u) : ∀ x, ∃ u, LocalStep Q e f x u :=
  fun x => ((rows x x).mp (fun _ => Iff.rfl)).imp (fun _ h => h.1)

theorem step_project (total : ∀ x, ∃ u, LocalStep Q e f x u) :
    ∀ x, ∃ a, Contact.A Q e a ∧ Contact.Agree Q e x a := by
  intro x
  obtain ⟨_,_,_,_,_,a,_,_,_,ea,xa,_⟩ := total x
  exact ⟨a,ea,xa⟩

theorem step_both (rows : ∀ x y, Contact.Row Q x y ↔
      ∃ u, LocalStep Q e f x u ∧ LocalStep Q e f y u) :
    ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y := by
  intro x y ex fx
  obtain ⟨u,h⟩ := step_total rows x
  exact (rows x y).mpr ⟨u,h,step_input ex fx h⟩

theorem step_cancel (rows : ∀ x y, Contact.Row Q x y ↔
      ∃ u, LocalStep Q e f x u ∧ LocalStep Q e f y u) :
    ∀ {x y u v}, LocalStep Q e f x u → LocalStep Q e f y v → Contact.Row Q u v → Contact.Row Q x y :=
  fun {_ _ _ v} xu yv row => (rows _ _).mpr ⟨v,step_output xu row,yv⟩

/-- Necessity follows from the full comparison law. The converse
    will use only forward comparisons against silent references. -/
theorem step_restrict (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) :
    (∀ x y, Contact.Row Q x y ↔
      ∃ u, LocalStep Q e f x u ∧ LocalStep Q e f y u) ∧
    (∀ k x a u v, Q k e → sx_quiet Q f a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) := by
  obtain ⟨total,all⟩ := lift_equality.mp eq
  refine ⟨?_,fun k x a u v _ _ same xu av => (all k x a u v xu av).mp same⟩
  intro x y
  constructor
  · intro row
    obtain ⟨u,xu⟩ := total x
    exact ⟨u,xu,step_input (fun t _ => row t) (fun t _ => row t) xu⟩
  rintro ⟨u,xu,yu⟩
  exact (Contact.whole Q x y).mpr fun k =>
    (all k x y u u xu yu).mpr (fun _ _ => Iff.rfl)

#print axioms step_input
#print axioms step_output
#print axioms step_total
#print axioms step_project
#print axioms step_both
#print axioms step_cancel
#print axioms step_restrict
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
