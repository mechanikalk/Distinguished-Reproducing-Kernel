import BCnReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f n A B x y a b L h : X}

/-- The common scale b gives b³y² = a³ + (b² A)a + b³ B.
    Only the first term is odd, ruling out a blank ordinate. -/
theorem bpo_tangent_scale (w : rw_marked Q e o f M D P)
    (prime : CountPrime Q e o n) (hA : Whole Q e o A) (hB : Whole Q e o B)
    (pt : BUPoint Q e o A B x y) (hb : Whole Q e o b) (eb : BPEven Q e o n b)
    (bx : am_mul Q e o b x a) (ha : Whole Q e o a) (oa : ¬ BPEven Q e o n a) :
    ∃ L C Y H, am_mul Q e o b b L ∧ am_mul Q e o b L C ∧
      am_mul Q e o y y Y ∧ am_mul Q e o C Y H ∧ Whole Q e o H ∧ ¬ BPEven Q e o n H ∧ ¬ SameRow Q y o := by
  obtain ⟨U,v,t,u,Y,⟨_,xx,cube⟩,Ax,Uv,tB,yy,Yo⟩ := pt.2.2
  have ra := am_star_axis w (whole_real w ha)
  obtain ⟨C,⟨L,bb,bL⟩,rC⟩ := denominator_cube w (ad_axis w bx)
  have hL := whole_mul w hb hb bb
  have rL := am_star_axis w (whole_real w hL)
  obtain ⟨s,aa,_⟩ := am_total w ra a
  obtain ⟨r,as',_⟩ := am_total w ra s
  have cU := aq_quad w bx (aq_quad w bx bx bb xx aa) bL cube as'
  obtain ⟨F,LA,_⟩ := am_total w rL A
  obtain ⟨G,Fa,_⟩ := am_total w (am_closed w LA (ad_axis w Ax)) a
  have cv := aq_quad w LA bx (aq_comm w bL rL) Ax Fa
  obtain ⟨V,Ct,_⟩ := am_total w rC t
  obtain ⟨W,CB,_⟩ := am_total w rC B
  obtain ⟨H,CY,_⟩ := am_total w rC Y
  have rG := ag_distrib w Uv cU cv Ct
  have Cu := am_move w CY am_refl ((rc_add_zero w am_refl).mp Yo) am_refl
  have VW := ag_distrib w tB Ct CB Cu
  have hs := whole_mul w ha ha aa
  have hr := whole_mul w ha hs as'
  have hG := whole_mul w (whole_mul w hL hA LA) ha Fa
  have hW := whole_mul w (whole_mul w hb hL bL) hB CB
  have eW := bp_even_times w (bp_even_times w eb hL bL) hB CB
  have eG := bp_even_times w (bp_even_times w (bp_even_times w eb hb bb) hA LA) ha Fa
  have odd : ¬ BPEven Q e o n H := fun eH =>
    bp_odd_product w prime ha hs oa (bp_odd_product w prime ha ha oa oa aa) as'
      (bp_even_diff w (bp_even_diff w eH eW VW) eG rG)
  refine ⟨L,C,Y,H,bb,bL,yy,CY,whole_add w (whole_add w hr hG rG) hW VW,odd,?_⟩
  intro yo
  exact odd (bhc_signed (cd_zero w prime.1
    ((am_zero w CY).mpr (.inr ((am_zero w yy).mpr (.inr yo))))))

/-- At the repeated input the scaled divided difference is
    3a² + b² A. Its parity is again the parity of a. -/
theorem bpo_tangent_lead (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n)
    (hA : Whole Q e o A) (hb : Whole Q e o b) (eb : BPEven Q e o n b)
    (bx : am_mul Q e o b x a) (ha : Whole Q e o a) (oa : ¬ BPEven Q e o n a)
    (bb : am_mul Q e o b b L) (form : BCuQuot Q e o A x x h) :
    ∃ R, am_mul Q e o L h R ∧ Whole Q e o R ∧ ¬ BPEven Q e o n R := by
  obtain ⟨U,l,p,c,xx,xl,xp,pU,cA⟩ := form
  have rL := am_closed w bb (ad_axis w bb)
  obtain ⟨s,aa,_⟩ := am_total w (am_star_axis w (whole_real w ha)) a
  obtain ⟨D,Lp,_⟩ := am_total w rL p
  obtain ⟨E,Lc,_⟩ := am_total w rL c
  obtain ⟨F,LA,_⟩ := am_total w rL A
  obtain ⟨R,Lh,_⟩ := am_total w rL h
  have LU := aq_quad w bx bx bb xx aa
  have ss := ag_distrib w (ag_distrib w xl xx xx xp) LU LU Lp
  have Ds := ag_distrib w pU Lp LU Lc
  have EF := ag_distrib w cA Lc LA Lh
  have hs := whole_mul w ha ha aa
  have hE := whole_add w (whole_add w hs hs ss) hs Ds
  have hF := whole_mul w (whole_mul w hb hb bb) hA LA
  have eD : BPEven Q e o n D := ⟨s,hs,(ri_double w two).mpr ss⟩
  have eF := bp_even_times w (bp_even_times w eb hb bb) hA LA
  exact ⟨R,Lh,whole_add w hE hF EF,fun ev => bp_odd_product w prime ha ha oa oa aa
    (bp_even_diff w (bp_even_diff w ev eF EF) eD (an_swap w Ds))⟩

#print axioms bpo_tangent_scale
#print axioms bpo_tangent_lead
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
