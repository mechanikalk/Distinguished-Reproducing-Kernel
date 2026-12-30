import ParticleBinomial
import ParticleBlendRay
import ParticleFrame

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

/-- Change the second entry of the column label while keeping its
    first entry at the unit. Project the resulting column by total
    order and undo the common third count on the two inner orders.
    The three resulting sections use one common column label. -/
theorem particle_label_slices (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (hi : Turn Q e o i) (ht : am_mul Q e o h t e) (rs : Aligned Q e s) :
    ∃ F' G' H', SectionSpan Q e o (fun _ => True) K F' ∧ SectionSpan Q e o (fun _ => True) K G' ∧ SectionSpan Q e o (fun _ => True) K H' ∧
      ∀ x a b A B C D E F G I J N,
        FramePoint Q e o f x a b → PlaneTerms Q e o a b A B C D E F G →
        am_mul Q e o r B I → am_mul Q e o t E J → am_mul Q e o t F N →
        ∃ Y Z W, F' x Y ∧ G' x Z ∧ H' x W ∧
          RayValue Q e o s a b o o Y ∧ RayValue Q e o s A I C o Z ∧ RayValue Q e o s D J N G W := by
  obtain ⟨y,pair⟩ := particle_frame_dual w am_unit rs
  obtain ⟨_,F',G',H',_,ff,gg,hh,_,_,_,_,take,_⟩ :=
    particle_components w kc two three (particle_column Q e o K y) hi
  have rh := ad_axis w ht
  refine ⟨SectionScale Q e o h F',SectionScale Q e o h G',H',
    fun _ col mul add eq => mul _ _ rh (ff _ col mul add eq),
    fun _ col mul add eq => mul _ _ rh (gg _ col mul add eq),hh,?_⟩
  intro x a b A B C D E F G I J N point terms rB tE tF
  obtain ⟨p,ss,_⟩ := am_total w rs s
  obtain ⟨q,sp,_⟩ := am_total w rs p
  have left : PlaneTerms Q e o e s e s p e s p q :=
    ⟨am_one_left,am_one_left,ss,am_one_left,am_one_right w rs,am_one_left,sp⟩
  obtain ⟨v,sb,_⟩ := am_total w rs b
  obtain ⟨z,sum⟩ := (an_group w).reversible.toProbeSum.total a v
  have pxy := pair x a b a v z point (am_one_right w point.1) (aq_comm w sb point.2.1) sum
  have rz := an_sum_axis w point.1 (am_closed w sb point.2.1) sum
  obtain ⟨u,zz,_⟩ := am_total w rz z
  obtain ⟨l,zu,_⟩ := am_total w rz u
  obtain ⟨_,tz,_⟩ := am_total w (ad_axis w tE) z
  obtain ⟨_,tu,_⟩ := am_total w (ad_axis w tE) u
  obtain ⟨_,first,second,last⟩ := take _ _ _ _ _ (particle_column_law w kc two three pxy zz zu tz tu)
  obtain ⟨lin,quad,cub⟩ := particle_binomial w two three left terms am_one_left sb sum zz zu rB tE tF
  exact ⟨z,u,l,⟨_,first,particle_reassociate w ht tz am_one_left⟩,
    ⟨_,second,particle_reassociate w ht tu am_one_left⟩,last,
    (particle_blend_linear w ss sp (am_null w) (am_null w)).mp lin,
    (particle_blend_quadratic w ss sp (am_null w)).mp quad,(particle_blend_ray w ss sp).mp cub⟩

theorem particle_ray_rows (w : rw_marked Q e o f M D₀ P)
    (read : RayValue Q e o s a b c d z)
    (same : SameRow Q a A ∧ SameRow Q b B ∧ SameRow Q c C ∧ SameRow Q d D) :
    RayValue Q e o s A B C D z := by
  have saved := read
  obtain ⟨p,_,_,_,_,_,ss,_⟩ := saved
  obtain ⟨_,sp,_⟩ := am_total w (ad_axis w ss) p
  exact (particle_blend_ray w ss sp).mp (particle_blend_move w ((particle_blend_ray w ss sp).mpr read) same)

#print axioms particle_label_slices
#print axioms particle_ray_rows
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
