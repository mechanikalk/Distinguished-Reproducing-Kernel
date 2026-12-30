import RHRegisterReturn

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
variable {H G A B R S N T : X → X → Prop}
variable {U V : X → X → X → Prop}


/-- Reopen the presentation containing the unit diagonal on the
    very same two tables. The supplied motion and additive slide
    occur together, at a single origin and a single incoming mark. -/
theorem register_contact
    (B : ∀ X : Type, (X → X → Prop) → X → X → X →
      (X → X → Prop) → (X → X → Prop) →
      (X → X → X → Prop) → (X → X → X → Prop) → Prop)
    (apply : ∀ (X : Type) (Q : X → X → Prop) (e o f : X)
      (R N : X → X → Prop) (K L : X → X → X → Prop),
      (∀ x y, Q x y → Q y x) → Q e e → Origin Q o →
      hs_perp_motion Q R → R f e → Slide Q f N → N o e →
      WholeReading Q e → Contact.Reproduce Q e → DirectionTests Q e →
      (∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x) →
      (∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y) →
      Q f f → (¬ Origin Q e) → (¬ Origin Q f) →
      (¬ ∀ t, Contact.A Q e t) →
      (∀ z, ContactArea Q e f e z ↔
      ∀ u v k l i j, ContactColumn Q e f u i → ContactColumn Q e f v j →
        ∃ t, ContactMinor Q u v k l z t ∧ ContactMinor Q i j k l e t) →
      (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) →
      (∀ b n u, Origin Q b → IntrinsicSum Q n u b → ¬ Q n u) →
      Seed.Reversible Q (IntrinsicSum Q) →
      hs_frame_base Q e o f R N → hs_axis_closure Q e →
      rax_solution Q e K L → DistinctAxis Q e → Concise.ContactInput.datum Q →
      Same Q e f o → Same Q f e o →
      ((∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    ∃ R f, hs_perp_motion Q R ∧ R f e ∧
    ∀ z, ContactArea Q e f e z ↔
      ∀ u v k l i j, ContactColumn Q e f u i → ContactColumn Q e f v j →
        ∃ t, ContactMinor Q u v k l z t ∧ ContactMinor Q i j k l e t) →
      ((∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∨
      (∀ b n u, Origin Q b → IntrinsicSum Q n u b → ¬ Q n u)) →
      ((∀ x y, Q x y → Q y x) ∧ Q e e ∧ WholeReading Q e ∧
    ∃ R S f j, ContactTransport Q R S ∧ R f e ∧ R e j ∧ Q j j ∧
      (∀ x u, R x u → ∀ y, Contact.A Q y x → ¬ Q y u) ∧
      (∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y) ∧
      ∃ M y, ContactForward Q f M ∧ M f y ∧ Q y e) →
      B X Q e o f R N K L)
    (X : Type) (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop)
    (s : rax_solution Q e K L) (pin : DistinctAxis Q e) :
    ∃ o f R N, B X (Links L) e o f R N K L := by
  obtain ⟨sol,axis,h⟩ := hs_exact_decode s pin (Links L) (.inr (fun _ _ => Iff.rfl))
  have loop := (hs_face_order s).2
  have test := contact_direction_iff.mpr ⟨loop,K,L,sol⟩
  have whole := raw_complete test
  have run := test.2.2.1
  obtain ⟨o,_,_,_,_,w⟩ := contact_chart test
  obtain ⟨f,R,N,base,closed⟩ := hs_frame_supply w
  obtain ⟨sym,zero,_,rot,fe,slide,oe,cover,_⟩ := id base
  have law := shear_comparison w loop rot fe
  have both := (shear_rank sym loop whole rot fe law).1
  have ff := (rot.1.edge fe fe).mpr loop
  have off : ¬ ∀ t, Contact.A (Links L) e t :=
    fun all => rot.2 _ _ fe e (frame_direction.mp (all f)) loop
  have rev := early_intrinsic_reversible sym loop zero rot fe run cover both slide oe
  have fo : Same (Links L) e f o := fun t et =>
    ⟨fun h => (hs_perp_line rot fe (rw_align et) h).elim,fun h => (zero t h).elim⟩
  have ef : Same (Links L) f e o := fun t ft =>
    ⟨fun h => (rot.2 f e fe t (total_aligned_flip (rw_align ft)) (sym _ _ h)).elim,
      fun h => (zero t h).elim⟩
  obtain ⟨joint,point,sign⟩ := shear_needed test
  exact ⟨o,f,R,N,apply _ _ _ _ _ _ _ _ _ sym loop zero rot fe slide oe whole run test cover
    both ff (fun z => z e loop) (fun z => z f ff) off law (self_point test)
    sign rev base closed sol axis h fo ef joint (.inl point) (shear_common joint)⟩

#print axioms register_contact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
