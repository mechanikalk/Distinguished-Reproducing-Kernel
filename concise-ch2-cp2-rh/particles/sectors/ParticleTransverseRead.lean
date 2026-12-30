import ParticleSectorPhases
import ParticleSectorMotion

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

/-- On the affine slice, turning the second axis through the
    unit phases extracts the constant term as an actual member.
    It remains a whole section, defined away from the slice too. -/
theorem particle_transverse_read (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (space : SharedSpace Q e o K L 𝒮) (mem : 𝒮 F')
    (chart : SectionChart Q e o f F' a b c d) :
    ∃ G', 𝒮 G' ∧ ∀ s x, FramePoint Q e o f x e s → G' x a := by
  let test := fun x A B C D => ∃ s p q, FramePoint Q e o f x e s ∧ SameRow Q a A ∧
    am_mul Q e o s s p ∧ am_mul Q e o s p q ∧ am_mul Q e o s b B ∧
    am_mul Q e o p c C ∧ am_mul Q e o q d D
  have family : ∀ i, NormAt Q e o i e → ∃ G', 𝒮 G' ∧
      ∀ x A B C D, test x A B C D → ∃ z, G' x z ∧ RayValue Q e o i A B C D z := by
    intro i unit
    obtain ⟨R',kr,lr,_,act⟩ := particle_transverse w kc lp unit
    obtain ⟨G',gg,read⟩ := particle_space_pull space kr lr mem
    refine ⟨G',gg,?_⟩
    rintro x A B C D ⟨s,p,q,point,aa,ss,sp,sb,pc,qd⟩
    obtain ⟨y,xy⟩ := kr.total x
    obtain ⟨_,_,prod⟩ := unit
    obtain ⟨h,ih,_⟩ := am_total w (ad_axis w prod) s
    obtain ⟨z,fz,ray⟩ := chart h y (act _ _ _ _ _ xy point ih)
    exact ⟨z,(read x y z xy).mpr fz,particle_ray_rows w
      (particle_dilate w ss sp sb pc qd (ad_axis w prod) ih ray) ⟨aa,am_refl,am_refl,am_refl⟩⟩
  obtain ⟨_,turn⟩ := turn_exists w
  obtain ⟨G',_,_,_,gg,_,_,_,take⟩ := particle_phase_family w turn space.2.1 test family
  refine ⟨G',gg,?_⟩
  intro s x point
  have rs := point.2.1
  obtain ⟨p,ss,_⟩ := am_total w rs s
  obtain ⟨q,sp,_⟩ := am_total w rs p
  obtain ⟨_,sb,_⟩ := am_total w rs b
  obtain ⟨_,pc,_⟩ := am_total w (am_closed w ss rs) c
  obtain ⟨_,qd,_⟩ := am_total w (am_closed w sp (am_closed w ss rs)) d
  exact (take x a _ _ _ ⟨s,p,q,point,am_refl,ss,sp,sb,pc,qd⟩).1

theorem particle_unit_slice (w : rw_marked Q e o f M D₀ P) :
    FramePoint Q e o f e e o :=
  ⟨am_unit,am_null w,o,am_zero_left,((an_group w).reversible.toProbeSum.zero (ra_origin w) e).2⟩

theorem particle_flat_chart (w : rw_marked Q e o f M D₀ P)
    (flat : ∀ s x, FramePoint Q e o f x e s → F' x a) :
    SectionChart Q e o f F' a o o o := by
  intro s x point
  have rs := point.2.1
  obtain ⟨_,ss,_⟩ := am_total w rs s
  have pz := am_zero_right w (am_closed w ss rs)
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  exact ⟨a,flat s x point,_,o,o,a,o,o,ss,pz,pz,(zero a).2,(zero o).1,
    am_zero_right w rs,(zero a).2⟩

#print axioms particle_transverse_read
#print axioms particle_unit_slice
#print axioms particle_flat_chart
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
