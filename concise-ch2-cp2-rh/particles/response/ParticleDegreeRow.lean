import ParticleDilation
import ParticleSample
import ParticleSymbols
import ThermalCurveOrder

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

/-- Read the four coefficients on the ray through the column label
    and compare each with the same diagonal. No prescribed coefficient,
    mass, metric factor or spectral formula enters this observation. -/
def DegreeRow (Q : X → X → Prop) (e o : X) (K : X → X → X → Prop)
    (x a q s m B C D : X) : Prop :=
  ap_value Q e o x x a ∧ hs_read Q e o true e x e o q s ∧
    ∃ z A b c d, K x x z ∧ RayLaw Q e o (fun v u => K v x u) x A b c d ∧
      am_mul Q e o z m A ∧ am_mul Q e o z B b ∧ am_mul Q e o z C c ∧ am_mul Q e o z D d

theorem particle_row_at (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (xx : ap_value Q e o x x a) :
    ∃ q s m B C D, DegreeRow Q e o K x a q s m B C D := by
  obtain ⟨z,compact,_⟩ := (ac_total w x x).1
  have hit := (kc _ _ _).mpr compact
  obtain ⟨_,b,c,d,_,q,s,m,_,B,C,D,_,_,law,read,_,_,_,_,_,_,zm,_,_,_,mb,mc,md,_⟩ :=
    particle_symbols w kc lp two three hit
  exact ⟨q,s,m,B,C,D,xx,read,z,e,b,c,d,hit,law,zm,
    particle_reassociate w zm mb am_one_left,particle_reassociate w zm mc am_one_left,
    particle_reassociate w zm md am_one_left⟩

/-- All count shells are attained. In particular the four tests
    used for independence below are genuine kernel observations. -/
theorem particle_row_count (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ca : rc_count Q e o a) :
    ∃ x q s m B C D, DegreeRow Q e o K x a q s m B C D := by
  obtain ⟨_,ea⟩ := (an_group w).reversible.toProbeSum.total e a
  obtain ⟨x,_,_,_,_,xx,_⟩ := thermal_curve_at w kc lp (roc_nonnegative w ca) ea
  exact ⟨x,particle_row_at w kc lp two three xx⟩

/-- The normalizer must be the reciprocal diagonal, and is live.
    Compare the actual ray with the column expansion before dividing. -/
theorem particle_row_terms (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (row : DegreeRow Q e o K x a q s m B C D) :
    ∃ u v b c, am_mul Q e o a a u ∧ am_mul Q e o a u v ∧
      am_mul Q e o t a b ∧ am_mul Q e o t u c ∧
      am_mul Q e o m b B ∧ am_mul Q e o m c C ∧ am_mul Q e o m v D ∧
      ¬ SameRow Q m o ∧ hs_cube Q e o s m ∧
      ∃ z, K x x z ∧ am_mul Q e o z m e := by
  obtain ⟨xx,read,z,A,b,c,d,hit,law,zm,zB,zC,zD⟩ := row
  have rt := an_sum_axis w (an_sum_axis w am_unit am_unit two) am_unit three
  obtain ⟨u,aa,_⟩ := am_total w xx.1 a
  obtain ⟨v,au,_⟩ := am_total w xx.1 u
  obtain ⟨i,ta,_⟩ := am_total w rt a
  obtain ⟨j,tu,_⟩ := am_total w rt u
  obtain ⟨ae,bi,cj,dv⟩ := particle_law_unique w kc two three (particle_column Q e o K x)
    law (particle_column_law w kc two three xx aa au ta tu)
  have inv := am_move w zm am_refl am_refl ae
  have mz := am_reverse w inv
  have nz := fun zo => am_one_live w ((am_zero w inv).mpr (.inl zo))
  have nm := fun mo => am_one_live w ((am_zero w inv).mpr (.inr mo))
  obtain ⟨_,_,_,_,_,_,_,M,_,_,_,_,_,_,_,other,_,_,_,_,_,_,zM,_,_,_,_,_,_,cube,_⟩ :=
    particle_symbols w kc lp two three hit
  have mM := (am_cancel w nz inv zM).mpr am_refl
  have ss := (hs_read_unique w read other).2
  obtain ⟨p,sp,sm⟩ := cube
  exact ⟨u,v,i,j,aa,au,ta,tu,particle_reassociate w mz (am_move w zB am_refl am_refl bi) am_one_left,
    particle_reassociate w mz (am_move w zC am_refl am_refl cj) am_one_left,
    particle_reassociate w mz (am_move w zD am_refl am_refl dv) am_one_left,nm,
    ⟨p,am_move w sp (am_rev ss) (am_rev ss) am_refl,am_move w sm (am_rev ss) am_refl (am_rev mM)⟩,z,hit,inv⟩

#print axioms DegreeRow
#print axioms particle_row_at
#print axioms particle_row_count
#print axioms particle_row_terms
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
