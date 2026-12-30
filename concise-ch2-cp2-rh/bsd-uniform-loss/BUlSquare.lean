import BQtReturn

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
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- On a retained prime power r = p d the ladder through d reads
    F(r)² = F(r²) + p F(d)². Nonnegative readings through n² therefore
    force F(n)² ≥ n by multiplying the bounds on the full prime blocks. -/
theorem bul_square (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (keep : BSpAvoid Q e o h n)
    (nx : BUCoeff Q e o A B h n x) (xx : am_mul Q e o x x y) (nm : am_mul Q e o n n m)
    (positive : ∀ j z, rc_count Q e o j → ¬ SameRow Q j o → Within Q e o j m →
      BUCoeff Q e o A B h j z → rc_count Q e o z) : Within Q e o n y := by
  let F := BUCoeff Q e o A B h
  have data := (bu_reading w hA hB mask).1
  have fac : BBFactors Q e o F := bsp_factor w hA hB ((bu_mask w hA hB).2 h mask).1
    (bo_begin (n := o) am_refl)
  have one : ∀ d u b, SameRow Q d e → F d u → am_mul Q e o u u b → Within Q e o d b := by
    intro d u b de du uu
    have eu := data.2.2 e d e u (count_one w) (am_one_live w) (am_rev de)
      (bu_start am_refl am_refl) du
    have eb := am_congr w am_one_left uu eu eu
    exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_trans de eb)⟩
  have prime : ∀ p k a, CountPrime Q e o p → ¬ CountDvd Q e o p h →
      rpow_at Q e o p k a → Within Q e o a n →
      ∀ v b, F a v → am_mul Q e o v v b → Within Q e o a b := by
    intro p k a hp ph pow
    refine rpow_induct pow (fun _ r => Within Q e o r n →
      ∀ v b, F r v → am_mul Q e o v v b → Within Q e o r b) ?_ ?_
    · exact fun _ d _ de _ u b => one d u b de
    intro j _ d r old ih _ pd rn v b rv vv
    have hd := bmo_count w hp.1 old
    have nd := bmo_live w hp.2.1 old
    have hr := count_mul w hp.1 hd pd
    have nr := aq_live w pd hp.2.1 nd
    have dn := within_trans w (divisor_within w hd nr
      ⟨p,hp.1,aq_comm w pd (cd_axis w hd)⟩) rn
    obtain ⟨u,du⟩ := data.1 d hd nd
    obtain ⟨z,uu,_⟩ := am_total w (am_star_axis w (whole_real w (data.2.1 d u hd nd du))) u
    obtain ⟨l,pu,_⟩ := am_total w (cd_axis w hp.1) u
    obtain ⟨c,pz,_⟩ := am_total w (cd_axis w hp.1) z
    obtain ⟨s,_,pr⟩ := cd_mul w hp.1 hr
    obtain ⟨t,ht,rr⟩ := cd_mul w hr hr
    obtain ⟨_,_,dr⟩ := cd_mul w hd hr
    have sd := am_compose w pr (aq_comm w dr (cd_axis w hr)) (bhc_assoc w pd dr rr)
    have nt := aq_live w rr nr nr
    obtain ⟨g,tg⟩ := data.1 t ht nt
    have hg := positive t g ht nt (be_both w hr hn rn rr nm) tg
    have add := bng_ladder w hA hB mask hp ph old r s d r t u v u v g l c b
      pd pr hd nd pd sd du rv du rv tg pu (am_compose w pu uu pz) vv
    exact within_trans w (be_mono w hp.1 (ih dn u z du uu) pd pz) ⟨g,hg,an_swap w add⟩
  refine row_count_descent w (fun a => ¬ SameRow Q a o → BSpAvoid Q e o h a →
    Within Q e o a n → ∀ z t, F a z → am_mul Q e o z z t → Within Q e o a t)
    ?_ hn nn keep (bo_inside w) x y nx xx
  intro a ha ih na good an z t az zz
  rcases hs_row_cases w a e with ae|ae
  · exact one a z t ae az zz
  obtain ⟨p,hp,pa⟩ := count_prime_factor w ha na ae
  obtain ⟨k,d,j,block⟩ := bx_block_exists w ha na hp pa
  obtain ⟨hd,nd,_,_,_,_,_,drop⟩ := bx_block_info w block
  obtain ⟨_,_,pow,hj,pj,dj⟩ := block
  have nj := fun jo => pj (cd_zero w hp.1 jo)
  have ja : CountDvd Q e o j a := ⟨d,hd,aq_comm w dj (cd_axis w hj)⟩
  have jn := within_trans w (divisor_within w hj na ja) an
  have dn := within_trans w (divisor_within w hd na ⟨j,hj,dj⟩) an
  obtain ⟨u,du⟩ := data.1 d hd nd
  obtain ⟨v,jv⟩ := data.1 j hj nj
  have hu := data.2.1 d u hd nd du
  have hv := data.2.1 j v hj nj jv
  obtain ⟨b,uu,_⟩ := am_total w (am_star_axis w (whole_real w hu)) u
  obtain ⟨c,vv,_⟩ := am_total w (am_star_axis w (whole_real w hv)) v
  have db := prime p k d hp (good p hp pa) pow dn u b du uu
  have jc := ih j hj drop nj (fun q hq qj => good q hq (cd_trans w qj ja)) jn v c jv vv
  have uv := fac p k d j a u v z hp pow hj pj dj du jv az
  have bc := aq_quad w uv uv uu vv zz
  have hb := whole_square w hu uu
  obtain ⟨_,_,bj⟩ := cd_mul w hb hj
  exact within_trans w (be_mono w hj db (aq_comm w dj (cd_axis w hj))
    (aq_comm w bj (cd_axis w hj))) (be_mono w hb jc bj bc)

#print axioms bul_square
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
