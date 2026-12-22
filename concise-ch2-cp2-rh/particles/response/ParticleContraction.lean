import ParticleDegreeRow
import ParticleMetric
import ParticleMoments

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

/-- Translate any observation, with any representatives of its
    entries, to the two measured projective coordinates. -/
theorem particle_row_normal (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (row : DegreeRow Q e o K x a q s m B C D) :
    ∃ u v i j, IntrinsicSum Q q s e ∧ am_mul Q e o s s u ∧ am_mul Q e o q q v ∧
      am_mul Q e o q u i ∧ am_mul Q e o s v j ∧ am_mul Q e o t i B ∧ am_mul Q e o t j C ∧
      am_mul Q e o q v D ∧ RayValue Q e o e m B C D e ∧ Aligned Q e m := by
  obtain ⟨k,d,b,c,aa,ak,ta,tk,mb,mc,md,_,sm,z,hit,zm⟩ :=
    particle_row_terms w kc lp two three row
  obtain ⟨h,ea⟩ := (an_group w).reversible.toProbeSum.total e a
  obtain ⟨_,qs,hs,hq⟩ := (zonal_coordinate (sign:=true) w row.1 am_refl ea).mp row.2.1
  obtain ⟨u,v,_,_,_,ss,qq,mb',mc',md',⟨_,qq',mul⟩,⟨i,qu,ti⟩,⟨j,sv,tj⟩⟩ :=
    particle_normalize w aa ak ta tk hs hq sm
  have law := particle_column_law w kc two three row.1 aa ak ta tk
  have rm := ad_axis w mb
  have sum := particle_ray_scale w (law e x z am_one_left hit)
    (am_one_right w rm) mb mc md (am_reverse w zm)
  exact ⟨u,v,i,j,qs,ss,qq,qu,sv,
    am_move w ti am_refl am_refl (am_congr w mb' mb am_refl am_refl),
    am_move w tj am_refl am_refl (am_congr w mc' mc am_refl am_refl),
    am_move w mul am_refl (am_congr w qq' qq am_refl am_refl)
      (am_congr w md' md am_refl am_refl),sum,rm⟩

/-- The weighted contraction from the inverse metric is detected
    by a single degree reading. The scale comes from the original
    cubic, including at the blank radial input. -/
theorem particle_contraction (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (row : DegreeRow Q e o K x a q s m B C D) :
    ∃ h b c y u S j, IntrinsicSum Q e a h ∧ am_mul Q e o s s b ∧
      am_mul Q e o h b s ∧ am_mul Q e o h h c ∧
      ChartBack Q e o true x x x y ∧ ChartMetric Q e o true x x y x ∧
      am_mul Q e o c x y ∧ ap_value Q e o y x u ∧ am_mul Q e o a c u ∧
      (∃ v, am_mul Q e o b b v ∧ am_mul Q e o u v S) ∧
      am_mul Q e o q s S ∧ am_mul Q e o q S j ∧ am_mul Q e o t j C ∧
      (∀ T, am_mul Q e o t T C ↔ SameRow Q T j) ∧
      ∀ q' s' T, hs_read Q e o true e x e o q' s' → (am_mul Q e o q' s' T ↔ SameRow Q T S) := by
  obtain ⟨_,_,_,j,_,_,qq,_,sv,_,tj,_⟩ := particle_row_normal w kc lp two three row
  obtain ⟨_,h,_,b,c,y,u,S,xx,ea,_,_,ss,hb,hh,back,metric,cy,yx,ac,v,qs,qS⟩ :=
    particle_metric w row.2.1 qq sv
  have same := ap_unique w xx row.1
  have nt := roc_live w (rc_succ (count_one w) two) three
  exact ⟨h,b,c,y,u,S,j,(ag_rows w am_refl same am_refl).mp ea,ss,hb,hh,back,metric,cy,yx,
    am_move w ac same am_refl am_refl,v,qs,qS,tj,fun _ =>
    ⟨fun test => (am_cancel w nt test tj).mpr am_refl,
     fun eq => am_move w tj am_refl (am_rev eq) am_refl⟩,
    fun _ _ T read => particle_symbol_unique w row.2.1 read qs T⟩

theorem particle_row_moments (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (third : am_mul Q e o t h e) (twice : IntrinsicSum Q h h p)
    (row : DegreeRow Q e o K x a q s m B C D) :
    ∃ v, am_mul Q e o q q v ∧ am_mul Q e o q v D ∧
      Blend Q e o m B C D e e e e e ∧ Blend Q e o m B C D o h p e q ∧
      Blend Q e o m B C D o o h e v ∧ Blend Q e o m B C D o o o e D := by
  obtain ⟨_,v,_,_,qs,ss,qq,qu,sv,ti,tj,qd,tot,rm⟩ := particle_row_normal w kc lp two three row
  exact ⟨v,qq,qd,particle_moments w two three third twice qs ss qq qu sv ti tj qd tot rm⟩

#print axioms particle_row_normal
#print axioms particle_contraction
#print axioms particle_row_moments
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
