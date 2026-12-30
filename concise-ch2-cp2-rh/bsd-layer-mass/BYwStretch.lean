import BYvModel

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {L : X}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- The square scale for the endpoint four times h yields a square at
    least h. The division by four is cancellation of the same row. -/
theorem byw_square_above (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e p) (four : am_mul Q e o p p q)
    (hh : rc_count Q e o h) (nh : ¬ SameRow Q h o)
    (qh : am_mul Q e o q h n) :
    ∃ j r, rc_count Q e o j ∧ ¬ SameRow Q j o ∧ am_mul Q e o j j r ∧
      Within Q e o h r ∧ Within Q e o r n := by
  have hp := rc_succ (count_one w) two
  have np := ri_two_live w two
  have hq := count_mul w hp hp four
  have nq := aq_live w four np np
  have hn := count_mul w hq hh qh
  obtain ⟨j,a,r,l,hj,nj,jj,ea,rn,qr,nl⟩ := byq_tail_scale w two four
    (count_one w) (am_one_live w) hn (be_pos w hn (aq_live w qh nq nh))
  have ar := am_congr w am_one_left ea am_refl am_refl
  have jr := am_move w jj am_refl am_refl ar
  exact ⟨j,r,hj,nj,jr,be_order w hq nq hh (count_mul w hj hj jr) qh qr nl,rn⟩

/-- Two applications of the preceding bound give a fourth power between
    h and 64h. The multiplier stays fixed as h varies. -/
theorem byw_fourth_above (w : rw_marked Q e o f M D P) :
    ∃ d, rc_count Q e o d ∧ ¬ SameRow Q d o ∧
      ∀ h a, rc_count Q e o h → ¬ SameRow Q h o → am_mul Q e o d h a →
        ∃ j r v, rc_count Q e o j ∧ ¬ SameRow Q j o ∧
          am_mul Q e o j j r ∧ am_mul Q e o r r v ∧
          Within Q e o h v ∧ Within Q e o v a := by
  obtain ⟨p,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have hp := rc_succ (count_one w) two
  have np := ri_two_live w two
  obtain ⟨q,hq,four⟩ := cd_mul w hp hp
  have nq := aq_live w four np np
  obtain ⟨t,ht,qq⟩ := cd_mul w hq hq
  obtain ⟨d,hd,tq⟩ := cd_mul w ht hq
  refine ⟨d,hd,aq_live w tq (aq_live w qq nq nq) nq,?_⟩
  intro h a hh nh dh
  obtain ⟨n,_,qh⟩ := cd_mul w hq hh
  obtain ⟨i,b,hi,ni,ii,hb,bn⟩ := byw_square_above w two four hh nh qh
  obtain ⟨m,hm,qi⟩ := cd_mul w hq hi
  obtain ⟨j,r,hj,nj,jj,ir,rm⟩ := byw_square_above w two four hi ni qi
  have hr := count_mul w hj hj jj
  obtain ⟨v,_,rr⟩ := cd_mul w hr hr
  obtain ⟨l,_,tb⟩ := cd_mul w ht (count_mul w hi hi ii)
  exact ⟨j,r,v,hj,nj,jj,rr,within_trans w hb (be_both w hi hr ir ii rr),
    within_trans w (be_both w hr hm rm rr (rr_square_product w qq ii qi tb))
      (be_mono w ht bn tb (bhc_assoc w tq qh dh))⟩

/-- A lower bound x² ≤ 2y at the cutoffs (s x)² with x = c j⁴ suffices
    for the whole tail. Pick j⁴ between 2h and 128h. Then 2h² ≤ x² and
    the scan through (s x)² is bounded by the one through (128 s c h)². -/
theorem byw_stretch (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o)
    (hc : rc_count Q e o c) (nc : ¬ SameRow Q c o)
    (lower : ∀ j r v x u n a y b, rc_count Q e o j → ¬ SameRow Q j o →
      am_mul Q e o j j r → am_mul Q e o r r v → am_mul Q e o c v x →
      am_mul Q e o s x u → am_mul Q e o u u n → am_mul Q e o x x a →
      BOScan Q e o (BSmSize Q e o G) o n y → IntrinsicSum Q y y b →
      Within Q e o a b) : BYqTail Q e o G := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨p,two⟩ := plus e e
  have hp := rc_succ (count_one w) two
  have np := ri_two_live w two
  obtain ⟨d,hd,nd,band⟩ := byw_fourth_above w
  obtain ⟨i,hi,dp⟩ := cd_mul w hd hp
  obtain ⟨k,hk,ci⟩ := cd_mul w hc hi
  obtain ⟨t,ht,sk⟩ := cd_mul w hs hk
  have nt := aq_live w sk ns (aq_live w ci nc (aq_live w dp nd np))
  obtain ⟨g,hg,tt⟩ := cd_mul w ht ht
  refine ⟨g,hg,aq_live w tt nt nt,byq_tail w data ht nt tt ?_⟩
  intro h l z m Y hh nh th sq ll scan
  obtain ⟨q,hq,ph⟩ := cd_mul w hp hh
  obtain ⟨a,ha,dq⟩ := cd_mul w hd hq
  obtain ⟨j,r,v,hj,nj,jj,rr,qv,va⟩ := band q a hq (aq_live w ph np nh) dq
  have hr := count_mul w hj hj jj
  have hv := count_mul w hr hr rr
  obtain ⟨x,hx,cv⟩ := cd_mul w hc hv
  obtain ⟨u,hu,sx⟩ := cd_mul w hs hx
  obtain ⟨n,hn,uu⟩ := cd_mul w hu hu
  obtain ⟨b,_,xx⟩ := cd_mul w hx hx
  obtain ⟨z',_,ca⟩ := cd_mul w hc ha
  have kh := am_compose w ci (am_compose w dp ph dq) ca
  have ul := be_mono w hs (be_mono w hc va cv ca) sx (bhc_assoc w sk kh th)
  have hl := count_mul w ht hh th
  have src := bmag_size_data w data
  obtain ⟨y,first⟩ := bo_exists w src (rc_null am_refl) hn
  obtain ⟨hy,yY⟩ := bsz_flat_mono w src (fun _ _ _ _ hit => hit.1)
    hn (count_mul w hl hl ll) (be_both w hu hl ul uu ll) first scan
  obtain ⟨B,yy⟩ := plus y y
  have bB := lower j r v x u n b y B hj nj jj rr cv sx uu xx first yy
  have qx := within_trans w qv (bmo_mul w (count_one w) hv
    (be_pos w hc nc) (bo_inside w) am_one_left cv)
  have hx' := within_trans w (show Within Q e o h q from ⟨h,hh,(ri_double w two).mp ph⟩) qx
  have hz := count_mul w hh hh sq
  obtain ⟨A,_,pz⟩ := cd_mul w hp hz
  have Ab := bmo_mul w hq hx qx hx' (am_compose w ph sq pz) xx
  exact within_trans w (be_order w hp np hz hy pz ((ri_double w two).mpr yy)
    (within_trans w Ab bB)) yY

#print axioms byw_square_above
#print axioms byw_fourth_above
#print axioms byw_stretch
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
