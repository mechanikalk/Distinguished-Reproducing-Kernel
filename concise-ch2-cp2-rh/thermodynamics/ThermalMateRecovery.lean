import ThermalMateUnique

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- Ordinary contact alone recovers exactly the live rows.
    The blank is invisible even when every output test is used. -/
theorem thermal_mate_raw (w : rw_marked Q e o f M D P)
    (ee : Q e e) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) {U' : X → Prop}
    (allU : ∀ a, U' a → TableLabels K L a) (hx : TableLabels K L x) :
    ((¬ Origin Q x) ∧ ∃ y, U' y ∧ SameRow Q x y) ↔
      ∃ t, TableLabels K L t ∧ Q x t ∧ ∃ y, U' y ∧ Q y t := by
  constructor
  · rintro ⟨live,y,uy,xy⟩
    obtain ⟨t,ht,xt⟩ := thermal_mate_contact w ee kc lp hx live
    exact ⟨t,ht,xt,y,uy,(xy t).mp xt⟩
  rintro ⟨t,_,xt,y,uy,yt⟩
  obtain ⟨_,cx⟩ := repeat_label w kc lp hx
  obtain ⟨_,cy⟩ := repeat_label w kc lp (allU y uy)
  exact ⟨fun ox => ox t xt,y,uy,(ac_level w (cube_input w cx).2 (cube_input w cy).2 yt).mpr xt⟩

/-- Testing a collection twice recovers its members up to row
    agreement. The proof needs no choice of representatives. -/
theorem thermal_mate_recover (w : rw_marked Q e o f M D P)
    (ee : Q e e) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) {U' : X → Prop}
    (allU : ∀ a, U' a → TableLabels K L a) (hx : TableLabels K L x) :
    (∃ y, U' y ∧ SameRow Q x y) ↔
      ∃ t, TableLabels K L t ∧ LabelMate K L e x t ∧ ∃ y, U' y ∧ LabelMate K L e y t := by
  constructor
  · rintro ⟨y,uy,xy⟩
    obtain ⟨t,ht,xt,ty⟩ := (thermal_mate_twice w ee kc lp hx (allU y uy)).mp xy
    exact ⟨t,ht,xt,y,uy,thermal_mate_symm w ee kc lp ty⟩
  rintro ⟨_,_,xt,y,uy,yt⟩
  exact ⟨y,uy,thermal_mate_single w ee kc lp hx (allU y uy) xt yt⟩

/-- A later collection contains every earlier row up to renaming
    precisely when it answers all the earlier tests. -/
theorem thermal_mate_preserve (w : rw_marked Q e o f M D P)
    (ee : Q e e) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) {U' V' : X → Prop}
    (allU : ∀ a, U' a → TableLabels K L a) (allV : ∀ a, V' a → TableLabels K L a) :
    (∀ x, U' x → ∃ y, V' y ∧ SameRow Q x y) ↔
      ∀ t, TableLabels K L t → (∃ x, U' x ∧ LabelMate K L e x t) →
        ∃ y, V' y ∧ LabelMate K L e y t := by
  constructor
  · rintro keep t _ ⟨x,ux,xt⟩
    obtain ⟨y,vy,xy⟩ := keep x ux
    exact ⟨y,vy,thermal_mate_move w ee kc lp xy xt⟩
  intro test x ux
  obtain ⟨t,ht,xt⟩ := thermal_mate_total w ee kc lp (allU x ux)
  exact (thermal_mate_recover w ee kc lp allV (allU x ux)).mpr
    ⟨t,ht,xt,test t ht ⟨x,ux,xt⟩⟩

#print axioms thermal_mate_raw
#print axioms thermal_mate_recover
#print axioms thermal_mate_preserve
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
