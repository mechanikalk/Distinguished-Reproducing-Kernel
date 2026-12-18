import RHRereadCell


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



theorem reread_second (sym : ∀ x y, Q x y → Q y x)
    (p : Contact.Paired Q H G) (q : Contact.Paired Q A B)
    (first : ∀ x u v, H x u → A x v → Contact.Row Q u v)
    (xu : G x u) (xv : B x v) : Contact.Row Q u v := by
  intro t
  obtain ⟨s,st⟩ := p.1.2.1 t
  obtain ⟨j,sj⟩ := q.1.1 s
  have row := first s t j st sj
  have eq := ((p.2.2 st xu).symm.trans (q.2.2 sj xv)).trans (row v).symm
  exact ⟨fun h => sym _ _ (eq.mp (sym _ _ h)),fun h => sym _ _ (eq.mpr (sym _ _ h))⟩

theorem reread_saturate (sym : ∀ x y, Q x y → Q y x) (p : Contact.Paired Q H G) :
    Contact.Paired Q (fun x v => ∃ u, H x u ∧ Contact.Row Q u v)
      (fun x v => ∃ u, G x u ∧ Contact.Row Q u v) :=
  repeat_paired.mpr (sc_swap sym (repeat_paired.mp
    (reread_names (repeat_paired.mpr (sc_swap sym (repeat_paired.mp (reread_names p)))))))

/-- The original return equation supplies a square root for a change
    of the ENTIRE comparison, in both slots at once. Every actual
    image is reached, and every two-step image has the required row. -/
theorem reread_square (cells : ∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) :
    ∀ H G, Contact.Paired Q H G → ∃ A B, Contact.Paired Q A B ∧
      (∀ x u, H x u → ∃ y, A x y ∧ A y u) ∧
      (∀ x u, G x u → ∃ y, B x y ∧ B y u) ∧
      (∀ x y z u, A x y → A y z → H x u → Contact.Row Q z u) ∧
      (∀ x y z u, B x y → B y z → G x u → Contact.Row Q z u) := by
  obtain ⟨sym,ee,whole⟩ := self_return_iff.mp cells
  obtain ⟨run,total⟩ := (raw_whole sym ee).mp whole
  intro H G p
  obtain ⟨a,ea⟩ := p.1.1 e
  obtain ⟨b,eb⟩ := p.2.1.1 e
  have live := (p.2.2 ea eb).mp ee
  have dir := (p.1.2.2 ea e).mp (.inl am_refl)
  rcases (recovery_axis cells a).mp dir with z|⟨A,B,i,q,ei,ia⟩
  · exact (z b live).elim
  have s := reread_saturate sym q
  have twice := repeat_paired.mpr (sc_join (repeat_paired.mp s) (repeat_paired.mp s))
  have hit : ∃ t, (∃ u, A e u ∧ Contact.Row Q u t) ∧ (∃ v, A t v ∧ Contact.Row Q v a) :=
    ⟨i,⟨i,ei,am_refl⟩,a,ia,am_refl⟩
  have first := fun x u v h g => reread_pin (x:=x) (u:=u) (v:=v) total twice p hit ea am_refl h g
  have second := fun x u v h g => reread_second (x:=x) (u:=u) (v:=v) sym twice p first h g
  refine ⟨_,_,s,?_,?_,fun x y z u xy yz xu => first x z u ⟨y,xy,yz⟩ xu,
    fun x y z u xy yz xu => second x z u ⟨y,xy,yz⟩ xu⟩
  · intro x u xu
    obtain ⟨y,xy⟩ := q.1.1 x
    obtain ⟨z,yz⟩ := q.1.1 y
    exact ⟨y,⟨y,xy,am_refl⟩,z,yz,first x z u
      ⟨y,⟨y,xy,am_refl⟩,z,yz,am_refl⟩ xu⟩
  intro x u xu
  obtain ⟨y,xy⟩ := q.2.1.1 x
  obtain ⟨z,yz⟩ := q.2.1.1 y
  exact ⟨y,⟨y,xy,am_refl⟩,z,yz,second x z u
    ⟨y,⟨y,xy,am_refl⟩,z,yz,am_refl⟩ xu⟩

#print axioms reread_second
#print axioms reread_saturate
#print axioms reread_square
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
