import ThermalPairShift

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- If A=1−p and B=1−q are inverse shifts, then Aq=−p. Hence
    |A|²=3|p|² gives 3|q|²=1 without choosing a square root. -/
theorem thermal_pair_third (w : rw_marked Q e o f M D P)
    (pp : ap_value Q e o p p a) (aa : IntrinsicSum Q a a t)
    (tt : IntrinsicSum Q t t e) (ta : IntrinsicSum Q t a m)
    (Ap : IntrinsicSum Q A p e) (ac : am_star Q e o A C) (AC : am_mul Q e o A C m)
    (AB : am_mul Q e o A B e) (Bq : IntrinsicSum Q B q e) (neg : IntrinsicSum Q e n o)
    (qq : ap_value Q e o q q b) :
    ∃ s, IntrinsicSum Q b b s ∧ IntrinsicSum Q s b e := by
  have g := an_group w
  have rA := ad_axis w AB
  obtain ⟨j,Aq,_⟩ := am_total w rA q
  have ej := ag_distrib w Bq AB Aq (am_one_right w rA)
  obtain ⟨_,jp⟩ := g.reversible.toProbeSum.total j p
  have zo := g.cancel (az_rotate w ej jp Ap) ((rc_add_zero w am_refl).mpr am_refl) am_refl
  have pj := an_swap w ((ag_rows w am_refl am_refl zo).mp jp)
  have jj := aq_norm w pp (sign_mul w neg pj) (an_self w neg) (sign_unit w neg) am_one_left
  obtain ⟨_,mb,_⟩ := am_total w (am_closed w AC (am_star_axis w (am_star_rev w ac))) b
  have ma := am_move w mb am_refl am_refl (ap_unique w (aq_norm w qq Aq ac AC mb) jj)
  have na : ¬ SameRow Q a o := by
    intro ao
    have to' := am_trans (am_rev ((rc_add_zero w ao).mp aa)) ao
    exact am_one_live w (am_trans (am_rev ((rc_add_zero w to').mp tt)) to')
  obtain ⟨s,bb⟩ := g.reversible.toProbeSum.total b b
  obtain ⟨d,sb⟩ := g.reversible.toProbeSum.total s b
  obtain ⟨_,ab,_⟩ := am_total w pp.1 b
  obtain ⟨_,tb,_⟩ := am_total w (an_sum_axis w pp.1 pp.1 aa) b
  obtain ⟨_,as',_⟩ := am_total w pp.1 s
  obtain ⟨_,ad,_⟩ := am_total w pp.1 d
  have eq := g.single (ag_distrib w bb ab ab as') (ad_right w g aa ab ab tb)
  have sum := ag_distrib w sb (am_move w as' am_refl am_refl eq) ab ad
  have de := (am_cancel w na ad (am_one_right w pp.1)).mpr
    (g.single sum (ad_right w g ta tb ab ma))
  exact ⟨s,bb,(ag_rows w am_refl am_refl de).mp sb⟩

/-- Two partner cells can give labels whose compact pairing is −1.
    The squared sizes required of the two input pairings are 1/4 and 1/3. -/
theorem thermal_pair_inputs (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    ∃ p q a b x y, Aligned Q e p ∧ Aligned Q e q ∧
      ap_value Q e o p p a ∧ ap_value Q e o q q b ∧
      (∃ t, IntrinsicSum Q a a t ∧ IntrinsicSum Q t t e) ∧
      (∃ t, IntrinsicSum Q b b t ∧ IntrinsicSum Q t b e) ∧
      (∀ u v, ap_value Q e o u v p → L u v x) ∧
      (∀ u v, ap_value Q e o u v q → L u v y) ∧ K x y o := by
  obtain ⟨p,a,t,A,C,m,v,n,rp,pp,aa,tt,ta,pm,Ap,ac,AC,vA,neg,cv⟩ := thermal_pair_shift w
  have rA := ad_axis w AC
  have nA : ¬ SameRow Q A o := fun z => pm.2 ((am_zero w AC).mpr (.inl z))
  obtain ⟨B,rB,_,_,AB,_⟩ := am_inverse w rA nA
  obtain ⟨q,rq,qB,_⟩ := ah_subtract w am_unit rB
  have Bq := an_swap w qB
  obtain ⟨b,qq,_⟩ := ap_total w q q
  have third := thermal_pair_third w pp aa tt ta Ap ac AC AB Bq neg qq
  obtain ⟨y,cy,ry⟩ := denominator_cube w rA
  obtain ⟨x,cx,rx⟩ := denominator_cube w rB
  obtain ⟨z,cz,_⟩ := denominator_cube w (am_star_axis w (am_star_rev w ac))
  obtain ⟨_,yx,_⟩ := am_total w ry x
  have unit : hs_cube Q e o e e := ⟨e,am_one_left,am_one_left⟩
  have inv := am_move w yx am_refl am_refl (cube_same w (hs_cube_product w cy cx AB yx) unit)
  have BC := aq_comm w (am_compose w vA AB (am_one_right w (ad_axis w vA))) rB
  obtain ⟨_,xz,_⟩ := am_total w rx z
  have prod := am_move w xz am_refl am_refl (cube_same w (hs_cube_product w cx cz BC xz) cv)
  have xy := hs_pair_product w (am_star_rev w (cube_adjoint w ac cy cz)) prod
  refine ⟨p,q,a,b,x,y,rp,rq,pp,qq,⟨t,aa,tt⟩,third,?_,?_,
    (kc _ _ _).mpr ⟨n,xy,o,o,neg,am_zero_left,am_zero_left⟩⟩
  · intro u v uv
    obtain ⟨c,pc⟩ := (an_group w).reversible.onto p o
    obtain ⟨d,AA,Ad⟩ := cy
    exact (lp _ _ _).mpr ⟨p,c,y,uv,pc,⟨A,d,ro_back w Ap pc,AA,Ad⟩,.inr inv⟩
  intro u v uv
  obtain ⟨c,qc⟩ := (an_group w).reversible.onto q o
  obtain ⟨d,BB,Bd⟩ := cx
  exact (lp _ _ _).mpr ⟨q,c,x,uv,qc,⟨B,d,ro_back w Bq qc,BB,Bd⟩,.inr (am_reverse w inv)⟩

#print axioms thermal_pair_third
#print axioms thermal_pair_inputs
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
