import RHContactLawReading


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

/-- One change suffices to place the representative. The old
    solution supplies this by composing its two occurrences. -/
theorem contactlaw_reach (h : (∃ x y, Q x y) ∧
    (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H k i → G x j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    ∀ x y t, Q t y ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) (kt : Q k t) (ka : Contact.A Q k a) :
    Origin Q a ∨ ∃ H G, Contact.Paired Q H G ∧ H k a := by
  have full := unitrow_expand h.2
  obtain ⟨e,ee⟩ := recenter_mark full.2 kt
  obtain ⟨cells,fixed,quiet,_⟩ := table_recover (recenter_at full ee).1
  rcases (reread_axis cells quiet fixed k t a kt).mp ka with zero|⟨H,G,u,p,ku,ua⟩
  · exact .inl zero
  have q := repeat_paired.mp p
  exact .inr ⟨_,_,repeat_paired.mpr (sc_join q q),u,ku,ua⟩

/-- Every possible opposite works, even if it is off the
    reference direction. No uniqueness of point names is needed. -/
theorem contactlaw_all (sym : ∀ x y, Q x y → Q y x)
    (hit : Origin Q u ∨ ∃ H G, Contact.Paired Q H G ∧ H k u)
    (ub : Contact.Match Q u k k b) (bu : Contact.Match Q b u k a) :
    ∀ v, Contact.Match Q u k k v → Contact.Match Q v u k a := by
  intro v uv
  have vb := raw_chain (raw_flip uv) ub
  exact raw_chain (raw_transpose sym (contactlaw_transport sym hit vb)) bu

theorem contactlaw_recover (h : (∃ x y, Q x y) ∧
    (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H k i → G x j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    ∀ x y t, Q t y ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) :
    ∀ r k t x, Q k t ↔ ∃ o d z a u, Origin Q o ∧
      PairLink Q r k d o ∧ PairLink Q d o r z ∧ Q t z ∧
      (Origin Q a ∨ ∃ H G, Contact.Paired Q H G ∧ H z a) ∧
      (∀ H G, Contact.Paired Q H G → ∀ y i j, Contact.A Q z y →
        H y i → G x j → Contact.Match Q i j y a) ∧
      ∀ v, Contact.Match Q u z z v → Contact.Match Q v u z a := by
  have full := unitrow_expand h.2
  have sym := unitrow_reverse h.2.2
  intro r k t x
  constructor
  · intro kt
    obtain ⟨o,d,_,blank,left,_⟩ := (full.2 r k t).mp kt
    obtain ⟨e,ee⟩ := recenter_mark full.2 kt
    obtain ⟨cells,fixed,quiet,order⟩ := table_recover (recenter_at full ee).1
    have old := And.intro cells (And.intro fixed quiet)
    obtain ⟨a,read⟩ := table_read old kt k x
    obtain ⟨u,b,ku,ub,bu⟩ := table_opposite old kt read.1
    refine ⟨o,d,k,a,u,blank,left,recenter_rev left,sym _ _ kt,
      contactlaw_reach h kt read.1,?_,contactlaw_all sym (contactlaw_reach h kt ku.1) ub.2.1 bu⟩
    intro H G p y i j ky yi xj
    have inv := reread_invariant.mp ((reread_transpose cells).mp order) H G p y x i j yi xj
    exact raw_chain (raw_flip inv) (contactlaw_transport sym (contactlaw_reach h kt ky) read.2.1)
  rintro ⟨o,d,z,_,_,blank,left,right,tz,_⟩
  exact (full.2 r k t).mpr ⟨o,d,z,blank,left,right,sym _ _ tz⟩

#print axioms contactlaw_reach
#print axioms contactlaw_all
#print axioms contactlaw_recover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
