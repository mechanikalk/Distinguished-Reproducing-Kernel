import RHShearCriterion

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


/-- Three applications of the very same shift, on point names.
    Neither the shift nor its iteration refers to a frame or a unit. -/
theorem shear_iteration (w : rw_marked Q e o f M D P) (loop : Q e e) :
    let step (x y p z : X) := ∃ a, ContactProduct Q x y p a ∧ IntrinsicSum Q p a z
    let C (x y p z : X) := ∃ a b, step x y p a ∧ step x y a b ∧ step x y b z
    ∀ x y p z, ContactArea Q x y p z ↔ C x y p z := by
  intro step C x y p z
  obtain ⟨d,base⟩ := hs_total w true am_unit am_unit x y
  have rd := hs_axis w base
  obtain ⟨c,cube,_⟩ := denominator_cube w rd
  apply (bare_power w loop base cube).1.trans
  obtain ⟨s,ds,dc⟩ := cube
  have change (u v : X) : step x y u v ↔ am_mul Q e o d u v := bare_shift w loop base
  constructor
  · intro cz
    obtain ⟨a,da,_⟩ := am_total w rd p
    obtain ⟨b,db,_⟩ := am_total w rd a
    obtain ⟨t,dt,_⟩ := am_total w rd b
    have tz := am_congr w (am_compose w dc (am_compose w ds da db) dt) cz am_refl am_refl
    exact ⟨a,b,(change p a).mpr da,(change a b).mpr db,
      (change b z).mpr (am_move w dt am_refl am_refl tz)⟩
  rintro ⟨a,b,pa,ab,bz⟩
  exact am_compose w dc (am_compose w ds ((change p a).mp pa) ((change a b).mp ab))
    ((change b z).mp bz)

/-- A single comparison at e,f suffices for the global formula.
    Every change of the two test columns then gives the same answer. -/
theorem shear_cubic (joint : (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    ∃ R f, hs_perp_motion Q R ∧ R f e ∧
    ∀ z, ContactArea Q e f e z ↔
      ∀ u v k l i j, ContactColumn Q e f u i → ContactColumn Q e f v j →
        ∃ t, ContactMinor Q u v k l z t ∧ ContactMinor Q i j k l e t)
    (side : (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∨
      (∀ b n u, Origin Q b → IntrinsicSum Q n u b → ¬ Q n u)) :
    let step (x y p z : X) := ∃ a, ContactProduct Q x y p a ∧ IntrinsicSum Q p a z
    let C (x y p z : X) := ∃ a b, step x y p a ∧ step x y a b ∧ step x y b z
    (∀ x y p, ∃ a, ∀ z, C x y p z ↔ Contact.Row Q z a) ∧
    (∀ x y p z, ContactArea Q x y p z ↔ C x y p z) ∧
    ∀ x y p z, C x y p z ↔ ∀ u v k l i j,
      ContactColumn Q x y u i → ContactColumn Q x y v j →
      ∃ t, ContactMinor Q u v k l z t ∧ ContactMinor Q i j k l p t := by
  intro step C
  have test := shear_direction joint side
  obtain ⟨_,_,_,_,_,w⟩ := contact_chart test
  have eq := shear_iteration w test.2.1
  refine ⟨?_,eq,fun x y p z => (eq x y p z).symm.trans (shear_all w test.2.1 x y p z)⟩
  intro x y p
  obtain ⟨a,one⟩ := bare_total w test.2.1 x y p
  exact ⟨a,fun z => (eq x y p z).symm.trans (one z)⟩

#print axioms shear_iteration
#print axioms shear_cubic
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
