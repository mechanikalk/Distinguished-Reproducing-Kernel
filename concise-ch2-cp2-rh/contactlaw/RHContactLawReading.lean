import RHContactLawOpposite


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

/-- Move a comparison from the unit to any of its images.
    At a blank image both contact tests are empty. -/
theorem contactlaw_transport (sym : ∀ x y, Q x y → Q y x)
    (hit : Origin Q v ∨ ∃ H G, Contact.Paired Q H G ∧ H e v)
    (m : Contact.Match Q e u e c) : Contact.Match Q v u v c := by
  rcases hit with zero|⟨_,_,p,ev⟩
  · intro H G p i j vi vj
    have zi := (sc_origin (repeat_paired.mp p) vi).mp zero
    have zj := (sc_origin (repeat_paired.mp p) vj).mp zero
    exact ⟨fun q => (zi u q).elim,fun q => (zj c q).elim⟩
  exact raw_transpose sym (raw_second (raw_transpose sym m)
    (rb_shift_back (sc_swap sym (repeat_paired.mp p))) ev ev)

/-- The projected name c replaces the unrestricted input u.
    The opposite v and the same c now serve every paired change. -/
theorem contactlaw_uniform (h : ∀ r k t x, Q k t ↔ ∃ o d z a u, Origin Q o ∧
      PairLink Q r k d o ∧ PairLink Q d o r z ∧ Q t z ∧
      (Origin Q a ∨ ∃ H G, Contact.Paired Q H G ∧ H z a) ∧
      (∀ H G, Contact.Paired Q H G → ∀ y i j, Contact.A Q z y →
        H y i → G x j → Contact.Match Q i j y a) ∧
      ∀ v, Contact.Match Q u z z v → Contact.Match Q v u z a) (ee : Q e e) (x : X) :
    ∃ c v, RawRead Q e e c c ∧ RawRead Q e c e v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H e i → G x j →
        Contact.Match Q i j v c := by
  obtain ⟨a,u,_,all,back⟩ := contactlaw_project h ee x
  obtain ⟨c,v,ec,ev,m,cv,uv⟩ := contactlaw_opposite h ee u
  have vu := contactlaw_transport (contactlaw_symmetry h) (contactlaw_fixed h ee ev) m
  refine ⟨c,v,contactlaw_named h ee ec,table_transfer (contactlaw_named h ee ev) cv,?_⟩
  intro H G p i j ei xj
  exact raw_chain (all H G p e i j (.inl am_refl) ei xj)
    (raw_chain (raw_flip (back v uv)) vu)

/-- Recover the earlier two return rules, including detection in
    every matching cell. The proof uses no scalar operations. -/
theorem contactlaw_extract (h : ∀ r k t x, Q k t ↔ ∃ o d z a u, Origin Q o ∧
      PairLink Q r k d o ∧ PairLink Q d o r z ∧ Q t z ∧
      (Origin Q a ∨ ∃ H G, Contact.Paired Q H G ∧ H z a) ∧
      (∀ H G, Contact.Paired Q H G → ∀ y i j, Contact.A Q z y →
        H y i → G x j → Contact.Match Q i j y a) ∧
      ∀ v, Contact.Match Q u z z v → Contact.Match Q v u z a) :
    (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H k i → G x j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    ∀ x y t, Q t y ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t := by
  refine ⟨?_,contactlaw_reverse h⟩
  intro k x kk
  obtain ⟨c,v,l,r,all⟩ := contactlaw_uniform h kk x
  refine ⟨c,v,l,r,?_⟩
  intro H G p i j a ki xj
  have m := all H G p i j ki xj
  exact ⟨fun h' => table_transfer (contactlaw_named h kk h'.1) (raw_chain (raw_flip m) h'.2),
    fun h' => ⟨h'.1,raw_chain m h'.2.1⟩⟩

#print axioms contactlaw_transport
#print axioms contactlaw_uniform
#print axioms contactlaw_extract
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
