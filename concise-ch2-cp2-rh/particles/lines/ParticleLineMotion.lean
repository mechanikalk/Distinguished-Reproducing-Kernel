import ParticlePartnerReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop} {R' : X → X → Prop}
variable {e o f s t : X}

/-- An action fixing the unit carries the second frame direction to
    a unit multiple of itself. The same scalar acts on the second
    coordinate of every point and the first coordinate stays fixed. -/
theorem particle_line_motion (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (kr : TableAction K R') (fix : R' e e) :
    ∃ s, NormAt Q e o s e ∧
      ∀ x z a b c, R' x z → FramePoint Q e o f x a b → am_mul Q e o s b c →
        FramePoint Q e o f z a c := by
  obtain ⟨y,fy⟩ := kr.total f
  obtain ⟨keep,_,add,mul⟩ := hs_action_linear w kc lp kr
  have basis := particle_primitive_basis w
  have target : PlaneFrame Q e o e e y :=
    ⟨basis.1,basis.2.1,keep fy fy basis.2.2.1,keep fix fy basis.2.2.2⟩
  obtain ⟨s,unit,sf⟩ := frame_phase w basis target
  refine ⟨s,unit,?_⟩
  rintro x z a b c xz ⟨ra,rb,u,bf,au⟩ sb
  obtain ⟨p,ap⟩ := kr.total a
  obtain ⟨q,uq⟩ := kr.total u
  have ae := am_one_right w ra
  have pa := am_congr w (mul fix ap ae) ae am_refl am_refl
  have cf := am_compose w (aq_comm w sb rb) sf (mul fy uq bf)
  exact ⟨ra,am_closed w sb rb,q,cf,(ag_rows w pa am_refl am_refl).mp (add ap uq xz au)⟩

/-- The second coordinate of the image of f identifies the phase as a row. -/
theorem particle_line_phase_unique (w : rw_marked Q e o f M D₀ P)
    (kr : TableAction K R') (unit : NormAt Q e o s e) (other : NormAt Q e o t e)
    (first : ∀ x z a b c, R' x z → FramePoint Q e o f x a b → am_mul Q e o s b c →
      FramePoint Q e o f z a c)
    (second : ∀ x z a b c, R' x z → FramePoint Q e o f x a b → am_mul Q e o t b c →
      FramePoint Q e o f z a c) :
    SameRow Q s t := by
  obtain ⟨z,fz⟩ := kr.total f
  have point : FramePoint Q e o f f o e :=
    ⟨am_null w,am_unit,f,am_one_left,((an_group w).reversible.toProbeSum.zero (ra_origin w) f).1⟩
  obtain ⟨_,_,ss⟩ := unit
  obtain ⟨_,_,tt⟩ := other
  exact (particle_frame_unique w
    (first f z o e s fz point (am_one_right w (ad_axis w ss)))
    (second f z o e t fz point (am_one_right w (ad_axis w tt)))).2

#print axioms particle_line_motion
#print axioms particle_line_phase_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
