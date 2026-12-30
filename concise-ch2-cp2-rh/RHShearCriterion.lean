import RHShearInvariance
import RHSelfCriterion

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


/-- Sufficiency uses only the rank and rotation proofs. -/
theorem shear_direction (joint : (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    ∃ R f, hs_perp_motion Q R ∧ R f e ∧
    ∀ z, ContactArea Q e f e z ↔
      ∀ u v k l i j, ContactColumn Q e f u i → ContactColumn Q e f v j →
        ∃ t, ContactMinor Q u v k l z t ∧ ContactMinor Q i j k l e t)
    (side : (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∨
      (∀ b n u, Origin Q b → IntrinsicSum Q n u b → ¬ Q n u)) : DirectionTests Q e := by
  have common := shear_common joint
  have turn := side.elim (shear_point_cycle common) (shear_cycle common)
  obtain ⟨sep,move⟩ := early_orbit common.2.1 turn
  obtain ⟨sym,loop,whole,_,_,_,_,tr,fe,ej,jj,quiet,both,_,_,m,fy,ye⟩ := common
  exact early_recover sym loop whole tr fe ej jj quiet both m fy ye sep move

/-- Necessity uses the area computation on the recovered plane. -/
theorem shear_all (w : rw_marked Q e o f M D P) (loop : Q e e) (x y p z : X) :
    ContactArea Q x y p z ↔ ∀ u v k l i j,
      ContactColumn Q x y u i → ContactColumn Q x y v j →
      ∃ t, ContactMinor Q u v k l z t ∧ ContactMinor Q i j k l p t := by
  obtain ⟨d,base⟩ := hs_total w true am_unit am_unit x y
  obtain ⟨c,cube,_⟩ := denominator_cube w (hs_axis w base)
  exact (bare_power w loop base cube).2

theorem shear_sign (w : rw_marked Q e o f M D P) (loop : Q e e) :
    ∀ b n u, Origin Q b → IntrinsicSum Q n u b → ¬ Q n u := by
  intro b n u blank nu edge
  have flip := hs_flip_marked w
  have hit : po_flip Q o n n := ⟨u,(ag_rows w am_refl am_refl ((am_is_zero w).mp blank)).mp nu,edge⟩
  exact (an_flip w).1.mp ((ap_contact ((un_level flip).mpr (.inl hit))).mp hit) loop

theorem shear_needed (tests : DirectionTests Q e) :
    ((∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    ∃ R f, hs_perp_motion Q R ∧ R f e ∧
    ∀ z, ContactArea Q e f e z ↔
      ∀ u v k l i j, ContactColumn Q e f u i → ContactColumn Q e f v j →
        ∃ t, ContactMinor Q u v k l z t ∧ ContactMinor Q i j k l e t) ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ b n u, Origin Q b → IntrinsicSum Q n u b → ¬ Q n u) := by
  obtain ⟨o,_,_,_,_,w⟩ := contact_chart tests
  exact ⟨shear_supply w tests.2.1,self_point tests,shear_sign w tests.2.1⟩

/-- With the common tests fixed, recognition, the opposite diagonal,
    the cycle and existence of the selected pair say the same thing. -/
theorem shear_equivalences (joint : (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    ∃ R f, hs_perp_motion Q R ∧ R f e ∧
    ∀ z, ContactArea Q e f e z ↔
      ∀ u v k l i j, ContactColumn Q e f u i → ContactColumn Q e f v j →
        ∃ t, ContactMinor Q u v k l z t ∧ ContactMinor Q i j k l e t) :
    let point := ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k
    let off := ∀ b n u, Origin Q b → IntrinsicSum Q n u b → ¬ Q n u
    let turn := ∃ H i n b, Contact.Paired Q H H ∧ H e i ∧ H i n ∧ H n b ∧ H b e ∧
      ¬ Contact.Row Q e n
    (point ↔ off) ∧ (off ↔ turn) ∧ (point ↔ Q e e ∧ ∃ K L, rax_solution Q e K L) := by
  intro point off turn
  have common := shear_common joint
  exact ⟨⟨fun p => (shear_needed (shear_direction joint (.inl p))).2.2,
           fun h => (shear_needed (shear_direction joint (.inr h))).2.1⟩,
    ⟨shear_cycle common,fun t => (shear_needed
      (contact_direction_iff.mpr (early_solution.mpr ⟨common,t⟩))).2.2⟩,
    ⟨fun p => contact_direction_iff.mp (shear_direction joint (.inl p)),
      fun s => self_point (contact_direction_iff.mpr s)⟩⟩

#print axioms shear_direction
#print axioms shear_all
#print axioms shear_sign
#print axioms shear_needed
#print axioms shear_equivalences
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
