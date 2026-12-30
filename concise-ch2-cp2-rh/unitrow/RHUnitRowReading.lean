import RHUnitRowSymmetry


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

/-- Reproduce an entire direction using only its own row. -/
theorem unitrow_run (h : (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j →
        (Q j i ↔ Q k x) ∧
        ∀ a, (Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) (ee : Q e e) : Contact.Reproduce Q e := by
  apply (raw_reproduce (unitrow_symmetry h) ee).mpr
  intro a
  refine ⟨?_,fun ⟨_,_,_,_,_,_,r⟩ => r.1⟩
  intro ea
  obtain ⟨u,v,l,r,all⟩ := h.1 e a ee
  exact ⟨e,u,u,v,l,r,((all Eq Eq (repeat_paired.mpr (sc_refl Q)) e a rfl rfl).2 a).mp
    ⟨ea,raw_self⟩⟩

theorem unitrow_read (h : (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j →
        (Q j i ↔ Q k x) ∧
        ∀ a, (Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) (ee : Q e e) (x : X) :
    ∃ a, RawRead Q e e x a := by
  have sym := unitrow_symmetry h
  have run := unitrow_run h ee
  obtain ⟨u,v,l,r,all⟩ := h.1 e x ee
  obtain ⟨a,w⟩ := raw_axis_total sym ee run r.1 l.1
  have read := ((all Eq Eq (repeat_paired.mpr (sc_refl Q)) e x rfl rfl).2 a).mpr w
  exact ⟨a,raw_of_match sym ee run read.1 read.2⟩

/-- Every paired image of a unit row has the same comparison. -/
theorem unitrow_invariant (h : (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j →
        (Q j i ↔ Q k x) ∧
        ∀ a, (Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) (ee : Q e e)
    (p : Contact.Paired Q H G) (ei : H e i) (xj : G x j) :
    Contact.Match Q e x i j := by
  obtain ⟨a,r⟩ := unitrow_read h ee x
  obtain ⟨_,_,_,_,all⟩ := h.1 e x ee
  have w := ((all Eq Eq (repeat_paired.mpr (sc_refl Q)) e x rfl rfl).2 a).mp ⟨r.1,r.2.1⟩
  exact raw_chain r.2.1 (raw_flip (((all H G p i j ei xj).2 a).mpr w).2)

/-- A positive cell with its first entry along a given unit
    has the comparison of that unit against itself. -/
theorem unitrow_positive (h : (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j →
        (Q j i ↔ Q k x) ∧
        ∀ a, (Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) (ee : Q e e)
    (ex : Contact.A Q e x) (xy : Q x y) : Contact.Match Q x y e e := by
  have sym := unitrow_symmetry h
  obtain ⟨_,_,p,hit⟩ := unitrow_reach h.1 ee xy ex
  obtain ⟨z,zy⟩ := p.2.1.2.1 y
  obtain ⟨a,r⟩ := unitrow_read h ee z
  have ez := (p.2.2 hit zy).mpr xy
  have ea := (r.2.1 Eq Eq (repeat_paired.mpr (sc_refl Q)) e e rfl rfl).mp ez
  have ae := ge_touch (frame_direction.mp r.1) ee (sym _ _ ea)
  have w := reread_rename sym ee (unitrow_run h ee) r (am_rev ae)
  exact raw_chain (raw_flip (unitrow_invariant h ee p hit zy)) w.2.1

theorem unitrow_decide (h : (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j →
        (Q j i ↔ Q k x) ∧
        ∀ a, (Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) (ee : Q e e) (x : X) : Q e x ∨ ¬ Q e x := by
  have sym := unitrow_symmetry h
  obtain ⟨a,r⟩ := unitrow_read h ee x
  have eq := r.2.1 Eq Eq (repeat_paired.mpr (sc_refl Q)) e e rfl rfl
  rcases r.1 with ae|off
  · exact .inl (eq.mpr (sym _ _ ((ae e).mpr ee)))
  exact .inr (fun ex => off ⟨e,ee,sym _ _ (eq.mp ex)⟩)

#print axioms unitrow_run
#print axioms unitrow_read
#print axioms unitrow_invariant
#print axioms unitrow_positive
#print axioms unitrow_decide
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
