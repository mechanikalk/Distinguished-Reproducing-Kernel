import ParticleBlend

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {e o f r t h k q s u v i j m B C D : X}

/-- The four normalized readings recover the unit, the quadrance,
    its square and its cube. The first two nonconstant weights use
    the same recovered third. -/
theorem particle_moments (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (third : am_mul Q e o t h e) (twice : IntrinsicSum Q h h k)
    (qs : IntrinsicSum Q q s e) (ss : am_mul Q e o s s u)
    (qq : am_mul Q e o q q v) (qu : am_mul Q e o q u i) (sv : am_mul Q e o s v j)
    (ti : am_mul Q e o t i B) (tj : am_mul Q e o t j C) (qd : am_mul Q e o q v D)
    (tot : RayValue Q e o e m B C D e) (rm : Aligned Q e m) :
    Blend Q e o m B C D e e e e e ∧ Blend Q e o m B C D o h k e q ∧
    Blend Q e o m B C D o o h e v ∧ Blend Q e o m B C D o o o e D := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have rq := ad_axis w qq
  have rs := ad_axis w ss
  have rv := am_closed w qq rq
  have ri := am_closed w qu (am_closed w ss rs)
  have rj := am_closed w sv rv
  have rb := am_closed w ti ri
  have rc := am_closed w tj rj
  have rd := am_closed w qd rv
  have bh := am_compose w (aq_comm w ti ri) third (am_one_right w ri)
  have ch := am_compose w (aq_comm w tj rj) third (am_one_right w rj)
  -- Subtract the third component's one-third share to obtain its two-thirds share.
  have rh := (ri_double w two).mpr twice
  have kh := ad_right w (an_group w) three rh am_one_left third
  obtain ⟨L,rl,_⟩ := am_total w (ad_axis w rh) j
  obtain ⟨_,ck,_⟩ := am_total w rc k
  have lj := ad_right w (an_group w) three rl am_one_left tj
  have cj := ag_distrib w kh ck ch (am_one_right w rc)
  have cl := am_move w ck am_refl am_refl
    ((an_group w).cancel (an_swap w cj) (an_swap w lj) am_refl)
  -- Split q into q² + qs and split each summand once more by q + s = 1.
  obtain ⟨p,qp,_⟩ := am_total w rq s
  have sp := aq_comm w qp rs
  have ji := ad_right w (an_group w) qs (raq_cross w sp qq sv) (raq_cross w qp ss qu) am_one_left
  have jd := ad_right w (an_group w) (an_swap w qs) sv qd am_one_left
  have pv := ag_distrib w (an_swap w qs) qp qq (am_one_right w rq)
  obtain ⟨H,id'⟩ := (an_group w).reversible.toProbeSum.total i D
  have lh := raq_medial w ji jd ((ri_double w two).mp rl) id' pv
  obtain ⟨_,_,_,g,b,_,ee,ec,ed,mg,bb,eb,gk⟩ := tot
  have unit := am_congr w ee am_one_left am_refl am_refl
  have mc := (ag_rows w am_refl (am_congr w ec am_one_left unit am_refl) am_refl).mp mg
  have bd := (ag_rows w am_refl (am_congr w ed am_one_left unit am_refl) am_refl).mp bb
  have gb := (ag_rows w am_refl (am_congr w eb am_one_left am_refl am_refl) am_refl).mp gk
  exact ⟨⟨m,B,C,D,g,b,am_one_right w rm,am_one_right w rb,am_one_right w rc,
      am_one_right w rd,mc,bd,gb⟩,
    ⟨o,i,L,D,L,H,am_zero_right w rm,bh,cl,am_one_right w rd,(zero L).1,id',lh⟩,
    ⟨o,o,j,D,j,D,am_zero_right w rm,am_zero_right w rb,ch,am_one_right w rd,
      (zero j).1,(zero D).1,jd⟩,
    ⟨o,o,o,D,o,D,am_zero_right w rm,am_zero_right w rb,am_zero_right w rc,
      am_one_right w rd,(zero o).1,(zero D).1,(zero D).1⟩⟩

#print axioms particle_moments
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
