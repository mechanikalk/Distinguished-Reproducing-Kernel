import ParticleRay

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P F G : X → X → Prop}
variable {K : X → X → X → Prop} {e o f s t : X}

/-- Two opposite readings recover two sections in the same span.
    The constructions are fixed for the whole domain. At each point
    the input readings themselves witness membership in the new graphs. -/
theorem particle_bisect (w : rw_marked Q e o f M D₀ P)
    (st : IntrinsicSum Q s t o) (rs : Aligned Q e s) (ns : ¬ SameRow Q s o)
    (left : SectionSpan Q e o (fun _ => True) K F)
    (right : SectionSpan Q e o (fun _ => True) K G) :
    ∃ U V, SectionSpan Q e o (fun _ => True) K U ∧
      SectionSpan Q e o (fun _ => True) K V ∧
      ∀ x a b k l y z, F x y → G x z → am_mul Q e o s b k → am_mul Q e o t b l →
        IntrinsicSum Q a k y → IntrinsicSum Q a l z → U x a ∧ V x b := by
  have g := an_group w
  have zero := g.reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨d,ee⟩ := g.reversible.toProbeSum.total e e
  obtain ⟨h,rh,_,_,_,hd,_⟩ :=
    am_inverse w (an_sum_axis w am_unit am_unit ee) (ri_two_live w ee)
  obtain ⟨r,rr,_,_,_,rS,_⟩ := am_inverse w rs ns
  obtain ⟨n,en,_⟩ := g.inverse e
  have rn := am_star_axis w (an_self w en)
  let U := SectionScale Q e o h (SectionAdd Q F G)
  let V := SectionScale Q e o r (SectionAdd Q (SectionScale Q e o n U) F)
  have spanU : SectionSpan Q e o (fun _ => True) K U := by
    intro S col scale add eq
    exact scale h _ rh (add F G (left S col scale add eq) (right S col scale add eq))
  refine ⟨U,V,spanU,?_,?_⟩
  · intro S col scale add eq
    exact scale r _ rr (add _ F (scale n U rn (spanU S col scale add eq))
      (left S col scale add eq))
  have undo : ∀ {u v a b}, am_mul Q e o u v e → am_mul Q e o v a b →
      am_mul Q e o u b a := by
    intro u v a b uv va
    obtain ⟨c,ub,_⟩ := am_total w (ad_axis w uv) b
    exact am_move w ub am_refl am_refl (am_rev (am_assoc w uv va am_one_left ub))
  intro x a b k l y z fy gz sb tb ak al
  obtain ⟨m,aa⟩ := g.reversible.toProbeSum.total a a
  have kl := ad_right w g st sb tb am_zero_left
  have yz := raq_medial w aa kl ak al (zero m).2
  have ua : U x a := ⟨m,⟨y,z,fy,gz,yz⟩,undo hd ((ri_double w ee).mpr aa)⟩
  obtain ⟨p,na,_⟩ := am_total w rn a
  have ap := ad_right w g en am_one_left na am_zero_left
  have py := az_rotate w (an_swap w ap) ak (zero k).1
  exact ⟨ua,k,⟨p,y,⟨a,ua,na⟩,fy,py⟩,undo rS sb⟩

#print axioms particle_bisect
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
