import RHRereadPoint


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



/-- Preserving all comparisons under every paired change is exactly
    commutation on rows. No assumption on Q is needed. -/
theorem reread_invariant :
    hs_pair_order Q ↔ (∀ H G, Contact.Paired Q H G → ∀ x y u v, H x u → G y v → Contact.Match Q x y u v) := by
  constructor
  · intro comm H G p x y u v xu yv A B q i j xi uj
    obtain ⟨l,il⟩ := p.1.1 i
    have row := comm (repeat_paired.mp p) (repeat_paired.mp q) xu uj xi il
    exact (p.2.2 il yv).trans (row v).symm
  intro inv H G A B x u j i l p q xu uj xi il t
  obtain ⟨s,st⟩ := p.2.1.2.1 t
  have m := inv H G (repeat_paired.mpr p) x s u t xu st
  exact (m A B (repeat_paired.mpr q) i j xi uj).symm.trans (p.2.2 il st)

/-- Equality in the unit row propagates to the full comparison
    table. Only the original cell-return equation is used. -/
theorem reread_order (cells : ∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) :
    ((∀ H G, Contact.Paired Q H G → ∀ y u v a, H e u → G y v →
      (RawRead Q e e y a ↔ RawRead Q e u v a)) ↔ hs_pair_order Q) ∧
    (hs_pair_order Q ↔ (∀ H G, Contact.Paired Q H G → ∀ x y u v a, H x u → G y v →
      (RawRead Q e x y a ↔ RawRead Q e u v a))) := by
  have full : hs_pair_order Q → (∀ H G, Contact.Paired Q H G → ∀ x y u v a, H x u → G y v →
      (RawRead Q e x y a ↔ RawRead Q e u v a)) := by
    intro comm H G p x y u v a xu yv
    exact (reread_equal cells).mp (reread_invariant.mp comm H G p x y u v xu yv) a
  have restrict : (∀ H G, Contact.Paired Q H G → ∀ x y u v a, H x u → G y v →
      (RawRead Q e x y a ↔ RawRead Q e u v a)) → (∀ H G, Contact.Paired Q H G → ∀ y u v a, H e u → G y v →
      (RawRead Q e e y a ↔ RawRead Q e u v a)) :=
    fun h H G p y u v a => h H G p e y u v a
  have base : (∀ H G, Contact.Paired Q H G → ∀ y u v a, H e u → G y v →
      (RawRead Q e e y a ↔ RawRead Q e u v a)) → hs_pair_order Q := by
    intro pin H G A B x a b c d p q xa ab xc cd
    obtain ⟨sym,ee,whole⟩ := self_return_iff.mp cells
    have total := ((raw_whole sym ee).mp whole).2
    obtain ⟨u,eu⟩ := p.1.1 e
    obtain ⟨v,uv⟩ := q.1.1 u
    obtain ⟨i,ei⟩ := q.1.1 e
    obtain ⟨j,ij⟩ := p.1.1 i
    have same : Contact.Row Q v j := by
      intro t
      obtain ⟨s,st⟩ := p.2.1.2.1 t
      have m := (reread_equal (x:=e) (y:=s) (u:=u) (v:=t) cells).mpr
        (fun a => pin H G (repeat_paired.mpr p) s u t a eu st)
      exact (m A B (repeat_paired.mpr q) i v ei uv).symm.trans (p.2.2 ij st)
    exact reread_pin total (repeat_paired.mpr (sc_join p q)) (repeat_paired.mpr (sc_join q p))
      ⟨u,eu,uv⟩ ⟨i,ei,ij⟩ same ⟨a,xa,ab⟩ ⟨c,xc,cd⟩
  exact ⟨⟨base,fun comm => restrict (full comm)⟩,⟨full,fun h => base (restrict h)⟩⟩

#print axioms reread_invariant
#print axioms reread_order
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
