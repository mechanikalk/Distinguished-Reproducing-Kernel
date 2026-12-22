import ParticlePath
import ParticleSupport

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

/-- Test a last flux equation along the actual sequence starting
    with the unit. This detects the label of the measured shell
    and also gives the entire support of the sequence there. -/
theorem particle_terminal (w : rw_marked Q e o f M D₀ P) (cj : rc_count Q e o j) (label : ZLabel Q e o j l) :
    (∀ h, rc_count Q e o h → ∃ i a, SameRow Q h i ∧ ZCoeff Q e o l i a) ∧
      (∀ i h a b, ZCoeff Q e o l i a → ZCoeff Q e o l h b → SameRow Q i h → SameRow Q a b) ∧
      (∀ i a, ZCoeff Q e o l i a → (¬ SameRow Q a o ↔ ShellProjection Q e o j i)) ∧
      ∀ z, (∃ i k a, SameRow Q j i ∧ ZCoeff Q e o z i a ∧ ¬ SameRow Q a o ∧
        ZFlux Q e o z i k a o) ↔ SameRow Q z l := by
  have rl := am_star_axis w (rc_self w (zlabel_count w cj label))
  refine ⟨fun _ ch => particle_path_total w rl ch,
    fun _ _ _ _ p q same => particle_path_single w p q same,
    fun _ _ path => particle_support w cj label path,?_⟩
  intro z
  constructor
  · rintro ⟨i,k,a,ji,path,live,flux⟩
    have ci := zcoeff_count path
    have rz : Aligned Q e z := by
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,za⟩ := flux
      exact ad_axis w za
    obtain ⟨p,t,q,u,_,ik,kp,ip,zq,qa,_,vb⟩ := (zflux_iff w ci rz).mp flux
    have qo := ((am_zero w qa).mp ((am_zero w vb).mpr (.inr am_refl))).resolve_right live
    have it : ZLabel Q e o i t := ⟨k,p,ik,kp,ip⟩
    exact am_trans ((rc_add_zero w qo).mp zq)
      ((particle_label_rows w ci cj it label).mpr (am_rev ji))
  intro zl
  obtain ⟨k,p,jk,kp,jp⟩ := label
  have label' : ZLabel Q e o j z := ⟨k,p,jk,kp,am_move w jp am_refl am_refl (am_rev zl)⟩
  have rz := am_star_axis w (rc_self w (zlabel_count w cj label'))
  obtain ⟨i,a,ji,path⟩ := particle_path_total w rz cj
  have ci := zcoeff_count path
  have seen := thermal_projection_count w cj ci (an_swap w jk)
  have live := (particle_support w cj label' path).mpr ((seen.1.trans seen.2).mpr
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev ji)⟩)
  obtain ⟨h,c,b,_,_,_,ib,_,_,_,detect,only,_⟩ := particle_census w ci
  have zb := (particle_label_rows w cj ci label' ib).mpr ji
  exact ⟨i,h,a,ji,path,live,(detect z a live).mpr ((only z).mpr zb)⟩

#print axioms particle_terminal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
