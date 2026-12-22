import ParticleRay

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {e o f x y d t b c h s q m : X}

/-- The spread s and quadrance q satisfy sx = q. Multiplying the
    four coefficients by the same determinant m = s³ therefore gives
    s³, tqs², tsq² and q³, including at zero quadrance. -/
theorem particle_normalize (w : rw_marked Q e o f M D₀ P)
    (xx : am_mul Q e o x x y) (xy : am_mul Q e o x y d)
    (tx : am_mul Q e o t x b) (ty : am_mul Q e o t y c)
    (hs : am_mul Q e o h s e) (hq : am_mul Q e o h q x)
    (sm : hs_cube Q e o s m) :
    ∃ u v B C D, am_mul Q e o s s u ∧ am_mul Q e o q q v ∧
      am_mul Q e o m b B ∧ am_mul Q e o m c C ∧ am_mul Q e o m d D ∧
      hs_cube Q e o q D ∧ (∃ i, am_mul Q e o q u i ∧ am_mul Q e o t i B) ∧
      (∃ i, am_mul Q e o s v i ∧ am_mul Q e o t i C) := by
  obtain ⟨u,ss,su⟩ := sm
  have rs := ad_axis w ss
  have ru := am_closed w ss rs
  have rm := am_closed w su ru
  obtain ⟨_,sx,_⟩ := am_total w rs x
  have sq := am_move w sx am_refl am_refl
    (am_rev (am_assoc w (am_reverse w hs) hq am_one_left sx))
  obtain ⟨v,uy,_⟩ := am_total w ru y
  obtain ⟨B,mb,_⟩ := am_total w rm b
  obtain ⟨C,mc,_⟩ := am_total w rm c
  obtain ⟨D,md,_⟩ := am_total w rm d
  obtain ⟨i,mx,_⟩ := am_total w rm x
  obtain ⟨j,my,_⟩ := am_total w rm y
  have qq := aq_quad w ss xx sq sq uy
  have qv := aq_quad w su xy sq uy md
  have qu := aq_quad w su (am_one_right w (ad_axis w xx)) sq (am_one_right w ru) mx
  have sv := aq_quad w su am_one_left (am_one_right w rs) uy my
  exact ⟨u,v,B,C,D,ss,qq,mb,mc,md,⟨v,qq,qv⟩,
    ⟨i,qu,raq_cross w mx tx mb⟩,⟨j,sv,raq_cross w my ty mc⟩⟩

#print axioms particle_normalize
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
