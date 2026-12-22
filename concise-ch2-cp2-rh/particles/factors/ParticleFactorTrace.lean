import ParticleFactorInverse
import ParticleFactorMotion

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

variable {F' G' H' I' J' : X → X → Prop}

variable {A' B' C' D' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Reading the inverse motion restores the multiplier paired to a. -/
theorem particle_factor_reciprocal (w : rw_marked Q e o f M D₀ P)
    (inv : ∀ x y, R' x y ↔ S' y x)
    (ab : am_mul Q e o a b e) (gain : MotionGain Q e o R' F' a) :
    MotionGain Q e o S' F' b := by
  intro x y i j xy fi fj
  obtain ⟨k,bk,_⟩ := am_total w (ad_axis w (am_reverse w ab)) i
  have ek := am_compose w (am_reverse w ab) (gain y x j i ((inv y x).mpr xy) fj fi) bk
  exact am_move w bk am_refl am_refl (am_congr w ek am_one_left am_refl am_refl)

/-- Evaluate the return sum just at the first recovered unit label.
    Its two readings are the two multipliers themselves. -/
theorem particle_factor_trace (w : rw_marked Q e o f M D₀ P)
    (unit : ap_value Q e o u u e)
    (first : ∀ x a, F' x a ↔ ap_value Q e o x u a)
    (ck : TableAction K R') (dk : TableAction K S')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (ab : am_mul Q e o a b e)
    (fg : MotionGain Q e o R' F' a) (fs : MotionGain Q e o S' F' b) :
    IntrinsicSum Q a b e := by
  obtain ⟨y,uy⟩ := ck.total u
  obtain ⟨z,uz⟩ := dk.total u
  obtain ⟨i,yu,_⟩ := ap_total w y u
  obtain ⟨j,zu,_⟩ := ap_total w z u
  have fe := (first u e).mpr unit
  have ai := fg u y e i uy fe ((first y i).mpr yu)
  have bj := fs u z e j uz fe ((first z j).mpr zu)
  have ia := am_congr w ai (am_one_right w (ad_axis w ab)) am_refl am_refl
  have jb := am_congr w bj (am_one_right w (ad_axis w (am_reverse w ab))) am_refl am_refl
  obtain ⟨n,ij⟩ := (an_group w).reversible.toProbeSum.total i j
  exact (ag_rows w ia jb (ap_unique w (ap_add w yu zu (back u y z uy uz) ij) unit)).mp ij

/-- The action on a reading also determines the action on its label.
    Compare against the two recovered frame points, using surjectivity. -/
theorem particle_factor_eigen (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (first : ∀ x a, F' x a ↔ ap_value Q e o x u a)
    (ck : TableAction K R') (star : am_star Q e o a b)
    (ab : am_mul Q e o a b e) (fg : MotionGain Q e o R' F' a)
    (uy : R' u y) : am_mul Q e o a u y := by
  obtain ⟨z,az,_⟩ := am_total w (ad_axis w ab) u
  have agreeAt : ∀ t, ∃ h, ap_value Q e o z t h ∧ ap_value Q e o y t h := by
    intro t
    obtain ⟨x,xt⟩ := ck.onto t
    obtain ⟨i,xu,_⟩ := ap_total w x u
    obtain ⟨j,tu,_⟩ := ap_total w t u
    have aj := fg x t i j xt ((first x i).mpr xu) ((first t j).mpr tu)
    obtain ⟨d,bd,_⟩ := am_total w (ad_axis w (am_reverse w ab)) j
    have ed := am_compose w (am_reverse w ab) aj bd
    have bi := am_move w bd am_refl am_refl (am_congr w ed am_one_left am_refl am_refl)
    obtain ⟨h,_,ih,_⟩ := am_star_total w xu.1
    exact ⟨h,ap_swap w (aq_second w tu star az bi) ih,
      ap_swap w ((hs_action_linear w kc lp ck).1 xt uy xu) ih⟩
  obtain ⟨_,ze,ye⟩ := agreeAt e
  obtain ⟨_,zf,yf⟩ := agreeAt f
  exact am_move w az am_refl am_refl
    (frame_separates w (particle_primitive_basis w) ze ye zf yf)

#print axioms particle_factor_reciprocal
#print axioms particle_factor_trace
#print axioms particle_factor_eigen
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
