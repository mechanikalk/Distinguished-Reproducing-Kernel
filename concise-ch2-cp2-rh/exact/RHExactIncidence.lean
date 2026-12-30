import RHExactAgreement

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}


/-- Every live direction has a reciprocal perpendicular. Its
    representative need not be a unit. -/
theorem exact_polar (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (equalize : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y ∧
      ∀ l, Contact.Agree Q l x y → Contact.Row Q x y ∨ Contact.A Q k l)
    (zero : Origin Q o) (et : Q e t) :
    ∃ f s, Q f s ∧ ∀ x, (Contact.A Q e x ↔ ∀ t, Contact.A Q f t → ¬ Q x t) ∧
      (Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t) := by
  obtain ⟨f,s,fs,left⟩ := exact_perp sym p equalize zero et
  obtain ⟨g,u,gu,right⟩ := exact_perp sym p equalize zero fs
  have ge := (right e).mpr (fun i fi ei => (left i).mp fi e (.inl am_refl) (sym _ _ ei))
  exact ⟨f,s,fs,fun x => ⟨(echo_line sym p gu ge et x).symm.trans (right x),left x⟩⟩

/-- Either the common reading has a contact, or both inputs are
    on the perpendicular. The latter is excluded off a direction. -/
theorem exact_join (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (equalize : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y ∧
      ∀ l, Contact.Agree Q l x y → Contact.Row Q x y ∨ Contact.A Q k l)
    (zero : Origin Q o) (project : ∀ k x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a)
    (a b : X) (off : ¬ Contact.A Q a b) : ∃ t, Q a t ∧ Q b t := by
  obtain ⟨k,s,ks,same,_⟩ := equalize a b
  obtain ⟨v,kv,av⟩ := project k a
  rcases echo_cases sym p ks v with z|⟨l,vl⟩
  · obtain ⟨f,t,ft,line⟩ := exact_perp sym p equalize zero ks
    have fa := (line a).mpr (fun i ki ai => z i ((av i ki).mp ai))
    have fb := (line b).mpr (fun i ki bi => z i ((av i ki).mp ((same i ki).mpr bi)))
    rcases echo_cases sym p ks a with blank|⟨u,au⟩
    · exact (off (.inr (fun ⟨i,ai,_⟩ => blank i ai))).elim
    exact (off ((echo_line sym p ft fa au b).mp fb)).elim
  obtain ⟨t,vt,dir,_⟩ := normalize_target sym p vl
  have kt := (dir k).mp kv
  have at' := (av t kt).mpr vt
  exact ⟨t,at',(same t kt).mp at'⟩

/-- Two distinct rows sharing a contact cannot both contact
    themselves. Otherwise the rows agree in both directions. -/
theorem exact_exception (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (equalize : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y ∧
      ∀ l, Contact.Agree Q l x y → Contact.Row Q x y ∨ Contact.A Q k l)
    (ee : Q e e) (de : Q d e) (df : Q d f) (miss : ¬ Q e f) : ¬ Q d d := by
  intro dd
  have off (ed : Contact.A Q e d) := miss ((ge_touch (frame_direction.mp ed) ee de f).mpr df)
  have row := exact_two sym p equalize ee off
    ((frame_directional sym).mpr (rb_shift_meet sym ee de))
    ((frame_directional sym).mpr (rb_shift_meet sym (sym _ _ de) dd))
  exact miss ((row f).mpr df)

#print axioms exact_polar
#print axioms exact_join
#print axioms exact_exception
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
