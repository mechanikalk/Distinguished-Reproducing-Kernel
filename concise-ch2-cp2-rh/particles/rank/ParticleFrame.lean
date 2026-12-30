import ParticlePlaneTerms

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {e o f a b c d s u v x y : X}

/-- Multiplying a point by a scalar multiplies both frame readings. -/
theorem particle_frame_scale (w : rw_marked Q e o f M D₀ P)
    (point : FramePoint Q e o f x a b)
    (su : am_mul Q e o s a u) (sv : am_mul Q e o s b v) (sx : am_mul Q e o s x y) :
    FramePoint Q e o f y u v := by
  obtain ⟨ra,rb,t,bf,at'⟩ := point
  obtain ⟨z,st,_⟩ := am_total w (ad_axis w sx) t
  exact ⟨am_closed w su ra,am_closed w sv rb,z,am_compose w sv bf st,ag_distrib w at' su st sx⟩

/-- The returned frame spans every point. The coordinate description
    contains both frame elements and survives scaling and addition. -/
theorem particle_frame_at (w : rw_marked Q e o f M D₀ P) (x : X) :
    ∃ a b, FramePoint Q e o f x a b := by
  have law := an_group w
  have zero := law.reversible.toProbeSum.zero (ra_origin w)
  refine raq_span w (fun z => ∃ a b, FramePoint Q e o f z a b)
    ⟨e,o,am_unit,am_null w,o,am_zero_left,(zero e).2⟩
    ⟨o,e,am_null w,am_unit,f,am_one_left,(zero f).1⟩ ?_ ?_ x
  · rintro s t z st ⟨a,b,point⟩
    obtain ⟨u,sa,_⟩ := am_total w (ad_axis w st) a
    obtain ⟨v,sb,_⟩ := am_total w (ad_axis w st) b
    exact ⟨u,v,particle_frame_scale w point sa sb st⟩
  rintro t y z ty ⟨a,b,ra,rb,p,bf,ap⟩ ⟨c,d,rc,rd,q,df,cq⟩
  obtain ⟨u,ac⟩ := law.reversible.toProbeSum.total a c
  obtain ⟨v,bd⟩ := law.reversible.toProbeSum.total b d
  have rv := an_sum_axis w rb rd bd
  obtain ⟨r,vf,_⟩ := am_total w rv f
  exact ⟨u,v,an_sum_axis w ra rc ac,rv,r,vf,
    raq_medial w ap cq ac (ad_right w law bd bf df vf) ty⟩

/-- Every aligned coordinate pair occurs. -/
theorem particle_frame_make (w : rw_marked Q e o f M D₀ P)
    (ra : Aligned Q e a) (rb : Aligned Q e b) :
    ∃ x, FramePoint Q e o f x a b := by
  obtain ⟨t,bf,_⟩ := am_total w rb f
  obtain ⟨x,ax⟩ := (an_group w).reversible.toProbeSum.total a t
  exact ⟨x,ra,rb,t,bf,ax⟩

/-- Pairing with the two frame elements determines both rows. -/
theorem particle_frame_unique (w : rw_marked Q e o f M D₀ P)
    (p : FramePoint Q e o f x a b) (q : FramePoint Q e o f x c d) :
    SameRow Q a c ∧ SameRow Q b d := by
  obtain ⟨ra,_,_,bf,ax⟩ := p
  obtain ⟨rc,_,_,df,cx⟩ := q
  obtain ⟨xe,xf⟩ := ap_coordinates w ax bf ra
  obtain ⟨ye,yf⟩ := ap_coordinates w cx df rc
  exact ⟨ap_unique w xe ye,ap_unique w xf yf⟩

/-- A fixed second point gives a linear pairing on the entire frame. -/
theorem particle_frame_pair (w : rw_marked Q e o f M D₀ P) (y : X) :
    ∃ u v, Aligned Q e u ∧ Aligned Q e v ∧
    ∀ x a b i j z, FramePoint Q e o f x a b →
      am_mul Q e o a u i → am_mul Q e o b v j → IntrinsicSum Q i j z → ap_value Q e o x y z := by
  obtain ⟨c,d,rc,rd,_,df,cy⟩ := particle_frame_at w y
  obtain ⟨u,ru,cu,_,_⟩ := am_star_total w rc
  obtain ⟨v,rv,dv,_,_⟩ := am_star_total w rd
  refine ⟨u,v,ru,rv,?_⟩
  rintro x a b i j z ⟨_,_,_,bf,ax⟩ au bv ij
  exact ap_formula w ax bf cy df cu dv au bv ij

/-- Conversely every pair of aligned coefficients comes from one
    second point, common to all arguments of the pairing. -/
theorem particle_frame_dual (w : rw_marked Q e o f M D₀ P)
    (ru : Aligned Q e u) (rv : Aligned Q e v) :
    ∃ y, ∀ x a b i j z, FramePoint Q e o f x a b →
      am_mul Q e o a u i → am_mul Q e o b v j → IntrinsicSum Q i j z → ap_value Q e o x y z := by
  obtain ⟨c,rc,_,cu,_⟩ := am_star_total w ru
  obtain ⟨d,rd,_,dv,_⟩ := am_star_total w rv
  obtain ⟨y,_,_,_,df,cy⟩ := particle_frame_make w rc rd
  refine ⟨y,?_⟩
  rintro x a b i j z ⟨_,_,_,bf,ax⟩ au bv ij
  exact ap_formula w ax bf cy df cu dv au bv ij

#print axioms particle_frame_scale
#print axioms particle_frame_at
#print axioms particle_frame_make
#print axioms particle_frame_unique
#print axioms particle_frame_pair
#print axioms particle_frame_dual
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
