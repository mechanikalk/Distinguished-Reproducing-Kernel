import ParticlePlaneSpan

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

/-- A section with a single scaling order has just one possible
    coefficient on each ray. The argument includes a blank output. -/
theorem particle_pure_coeff (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sec : SectionSpan Q e o (fun _ => True) K F') (hit : F' x z) (law : RayLaw Q e o F' x a b c d) :
    (SectionPower Q e o F' o → SameRow Q a z) ∧
    (SectionPower Q e o F' e → SameRow Q b z) ∧
    (SectionPower Q e o F' r → SameRow Q c z) ∧
    (SectionPower Q e o F' t → SameRow Q d z) := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have read : ∀ j s y v u, SectionPower Q e o F' j → am_mul Q e o s x y →
      F' y v → rpow_at Q e o s j u → am_mul Q e o u z v := by
    intro j s y v u power sx fy su
    obtain ⟨_,_,sw,wz,fy'⟩ := power s x y z sx hit
    exact am_move w wz (rpow_unique w sw su) am_refl (particle_section_single w kc two three sec fy' fy)
  refine ⟨?_,?_,?_,?_⟩
  · intro power
    have ray : RayLaw Q e o F' x z o o o := by
      intro s y v sx fy
      have rs := ad_axis w sx
      obtain ⟨_,ss,_⟩ := am_total w rs s
      have zo := am_zero_right w (am_closed w ss rs)
      have zv := am_congr w am_one_left (read _ _ _ _ _ power sx fy (rpow_zero rs)) am_refl am_refl
      exact ⟨_,o,o,z,o,o,ss,zo,zo,(zero z).2,(zero o).1,am_zero_right w rs,
        (rc_add_zero w am_refl).mpr zv⟩
    exact (particle_law_unique w kc two three sec law ray).1
  · intro power
    have ray : RayLaw Q e o F' x o z o o := by
      intro s y v sx fy
      have rs := ad_axis w sx
      obtain ⟨_,ss,_⟩ := am_total w rs s
      have zo := am_zero_right w (am_closed w ss rs)
      exact ⟨_,o,o,o,z,v,ss,zo,zo,(zero o).1,(zero z).2,
        read _ _ _ _ _ power sx fy (rpow_one w rs),(zero v).1⟩
    exact (particle_law_unique w kc two three sec law ray).2.1
  · intro power
    have ray : RayLaw Q e o F' x o o z o := by
      intro s y v sx fy
      have rs := ad_axis w sx
      obtain ⟨_,ss,_⟩ := am_total w rs s
      have sz := read _ _ _ _ _ power sx fy (rpow_succ (rpow_one w rs) two ss)
      exact ⟨_,v,o,v,o,o,ss,sz,am_zero_right w (am_closed w ss rs),
        (zero v).1,(zero o).1,am_zero_right w rs,(zero v).2⟩
    exact (particle_law_unique w kc two three sec law ray).2.2.1
  intro power
  have ray : RayLaw Q e o F' x o o o z := by
    intro s y v sx fy
    have rs := ad_axis w sx
    obtain ⟨p,ss,_⟩ := am_total w rs s
    obtain ⟨_,sp,_⟩ := am_total w rs p
    obtain ⟨j,pz,_⟩ := am_total w (am_closed w ss rs) z
    have sz := read _ _ _ _ _ power sx fy (rpow_succ (rpow_succ (rpow_one w rs) two ss) three sp)
    exact ⟨p,o,j,o,j,v,ss,am_zero_right w (am_closed w ss rs),pz,
      (zero o).1,(zero j).1,particle_reassociate w sp pz sz,(zero v).1⟩
  exact (particle_law_unique w kc two three sec law ray).2.2.2

theorem particle_blend_weights (w : rw_marked Q e o f M D₀ P)
    (read : Blend Q e o a b c d I J N W y)
    (aa : SameRow Q a A) (bb : SameRow Q b B) (cc : SameRow Q c C) (dd : SameRow Q d D)
    (yz : SameRow Q y z) : Blend Q e o A B C D I J N W z := by
  obtain ⟨_,_,_,_,_,_,ai,bj,cn,dw,ik,jl,mn⟩ := read
  exact ⟨_,_,_,_,_,_,am_move w ai aa am_refl am_refl,am_move w bj bb am_refl am_refl,
    am_move w cn cc am_refl am_refl,am_move w dw dd am_refl am_refl,ik,jl,
    (ag_rows w am_refl am_refl yz).mp mn⟩

#print axioms particle_pure_coeff
#print axioms particle_blend_weights
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
