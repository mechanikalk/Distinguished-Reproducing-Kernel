import ParticleOrbitAdditive

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P F' G' A' B' : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f r t y u v : X}

/-- Two labels with unit mutual pairing cannot cover a perpendicular
    frame by their blank loci. A common blank label would be zero.
    In the mixed case one frame direction would span the other label. -/
theorem particle_oblique_frame (w : rw_marked Q e o f M D₀ P)
    (ey : ap_value Q e o e y e) (basis : PlaneFrame Q e o e u v)
    (left : ap_value Q e o u e o ∨ ap_value Q e o u y o)
    (right : ap_value Q e o v e o ∨ ap_value Q e o v y o) : False := by
  have common : ∀ x, ap_value Q e o e x e → ap_value Q e o u x o → ap_value Q e o v x o → False := by
    intro x ex ux vx
    have xo := frame_separates w basis (ap_swap w ux am_star_zero) (ap_zero w u)
      (ap_swap w vx am_star_zero) (ap_zero w v)
    exact am_one_live w (ap_unique w (ap_compat w ex am_refl xo am_refl)
      (ap_swap w (ap_zero w e) am_star_zero))
  have mixed : ∀ a b, PlaneFrame Q e o e a b → ap_value Q e o a e o → ap_value Q e o b y o → False := by
    intro a b pair ae by'
    have na := fun ao => pair.1 ((ah_anisotropic w pair.2.1).mpr ao)
    have nb := fun bo => pair.1 ((ah_anisotropic w pair.2.2.1).mpr bo)
    obtain ⟨_,be⟩ := (particle_primitive_perp w na nb pair.2.2.2 e).mp ae
    exact am_one_live w (ap_unique w ey (ap_linear w by' be (am_zero_right w (ad_axis w be))))
  rcases left with ue|uy
  · rcases right with ve|vy
    · exact common e (ap_scalar w am_unit) ue ve
    exact mixed u v basis ue vy
  rcases right with ve|vy
  · exact mixed v u ⟨basis.1,basis.2.2.1,basis.2.1,ap_swap w basis.2.2.2 am_star_zero⟩ ve uy
  exact common y ey uy vy

/-- The sum of the square and the mixed product factors through the
    first coordinate and the sum of the two coordinates. Its blank
    readings include f and e minus f, yet exclude their sum e. -/
theorem particle_orbit_oblique (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (first : ∀ x a, F' x a ↔ ap_value Q e o x e a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x f a)
    (pa : PowerSpace Q e o K r A') (pb : PowerSpace Q e o K r B')
    (ff : SectionProduct Q e o F' F' A') (fg : SectionProduct Q e o F' G' B') :
    ∃ S', PowerSpace Q e o K r S' ∧ (∃ x z, S' x z ∧ ¬ SameRow Q z o) ∧
      ¬ AdditiveZeros Q o S' ∧ ¬ FrameZeros Q e o S' := by
  let H' := SectionAdd Q F' G'
  let S' := SectionAdd Q A' B'
  have pf := (particle_primitive_label w kc two three (F':=F')).mpr ⟨e,first⟩
  have pg := (particle_primitive_label w kc two three (F':=G')).mpr ⟨f,second⟩
  have ph : PowerSpace Q e o K e H' := (particle_power_space w kc lp e).2.1.2 F' G' pf pg
  have ps : PowerSpace Q e o K r S' := (particle_power_space w kc lp r).2.1.2 A' B' pa pb
  have factor : SectionProduct Q e o F' H' S' := by
    rintro x a b c fa ⟨i,j,fi,gj,ij⟩ ⟨p,q,ap,bq,pq⟩
    exact particle_merge w ij (ff x a i p fa fi ap) (fg x a j q fa gj bq) pq
  have blank := particle_orbit_product_zero w kc two three pf.1 ph.1 ps.1 factor
  have base := particle_primitive_basis w
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have fe := (first e e).mpr base.2.1
  have he : H' e e := ⟨e,o,fe,(second e o).mpr base.2.2.2,(zero e).2⟩
  have se := particle_line_unit_product w kc two three ps.1 factor fe he
  refine ⟨S',ps,⟨e,e,se,am_one_live w⟩,?_,?_⟩
  · intro closed
    have fo := (first f o).mpr (ap_swap w base.2.2.2 am_star_zero)
    obtain ⟨g,eg,_⟩ := (an_group w).inverse e
    obtain ⟨z,_,_,_,gf,az⟩ := particle_frame_make w am_unit (an_axis w eg).1
    obtain ⟨ze,zf⟩ := ap_coordinates w az gf am_unit
    have hz : H' z o := ⟨e,g,(first z e).mpr ze,(second z g).mpr zf,eg⟩
    have sum := particle_regroup w az (an_swap w ((an_left w eg).mp gf)) (zero e).2
    have so := closed z f e ((blank z).mpr (.inr hz)) ((blank f).mpr (.inl fo)) sum
    exact am_one_live w (particle_section_single w kc two three ps.1 se so)
  obtain ⟨y,label⟩ := (particle_primitive_label w kc two three).mp ph
  have read : ∀ x, S' x o → ap_value Q e o x e o ∨ ap_value Q e o x y o := by
    intro x sx
    rcases (blank x).mp sx with fx|hx
    · exact .inl ((first x o).mp fx)
    exact .inr ((label x o).mp hx)
  rintro ⟨i,j,basis,si,sj⟩
  exact particle_oblique_frame w ((label e e).mp he) basis (read i si) (read j sj)

#print axioms particle_oblique_frame
#print axioms particle_orbit_oblique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
