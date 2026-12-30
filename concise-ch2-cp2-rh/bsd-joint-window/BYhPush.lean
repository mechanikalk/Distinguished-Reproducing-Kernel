import BYhAccum
import BYfPush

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
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

variable {E₀ : Prop}

/-- The first persistent nonnegative comparison leaves only finitely
    many earlier charges in the opposite orientation. -/
theorem byh_early (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hk : Whole Q e o k) (zk : IntrinsicSum Q z k o)
    (hs' : rc_count Q e o σ) (pulses : BYhPulse Q e o F z σ E₀) :
    ∃ c, rc_count Q e o c ∧ ∀ n, BDsHigh Q e o F e n k c → E₀ := by
  obtain ⟨a,D,p,H,V,ha,_,_,aa,dd,sp,hv,low⟩ := pulses e (count_one w)
  obtain ⟨m,hm,box⟩ : ∃ m, rc_count Q e o m ∧ Box Q e o k m := by
    rcases hk with hk|⟨m,hm,mk⟩
    · exact ⟨k,hk,be_self w hk⟩
    exact ⟨m,hm,m,hm,bo_inside w,.inr mk⟩
  obtain ⟨g,hg,early⟩ := bds_finite w (bo_sum_data w (bo_sum_data w data)) ha
  obtain ⟨c,hc,mg⟩ := cd_mul w hm hg
  refine ⟨c,hc,?_⟩
  rintro n ⟨i,_,u,x,y,hi,ni,_,_,total,ku,ci,high⟩
  rcases rc_distance w hi ha with ⟨d,hd,id'|ad⟩
  · have xc := bk_upper w (bq_box_mul w box (early i u hi ni ⟨d,hd,id'⟩ total) ku mg)
    exact (read_no_back w high (within_trans w xc
      (be_mono w hc (be_pos w hi ni) (am_one_right w (cd_axis w hc)) ci))).elim
  obtain ⟨t,zu,_⟩ := am_total w (am_star_axis w (whole_real w (whole_neg w hk (an_swap w zk)))) u
  rcases low i u t hi ⟨d,hd,ad⟩ total zu with done|⟨s,hs,ht⟩
  · exact done
  have hd := count_add w ha ha aa
  have hH := count_mul w hs' (count_mul w hd hd dd) sp
  have hh := count_add w hH hH hv
  exact (read_no_back w high (within_trans w ⟨t,count_add w hh hs ht,
    an_swap w (ad_right w (an_group w) zk zu ku am_zero_left)⟩
    ⟨y,count_mul w hc hi ci,((an_group w).reversible.toProbeSum.zero (ra_origin w) y).1⟩)).elim

/-- Accumulate as many full squares as needed before allowing for
    all the remaining spacings of the very same divisor pass. -/
theorem byh_push (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hz : Whole Q e o z)
    (two : IntrinsicSum Q e e δ) (four : am_mul Q e o δ δ φ)
    (sq : am_mul Q e o φ φ σ) (pulses : BYhPulse Q e o F z σ E₀) :
    BYfRise Q e o (BODiv Q e o F) z E₀ := by
  intro k hk
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have hd := rc_succ (count_one w) two
  have hf := count_mul w hd hd four
  obtain ⟨j,zj⟩ := grp.reversible.onto z o
  have hj := whole_neg w hz zj
  obtain ⟨c,hc,early⟩ := byh_early w data hj zj (count_mul w hf hf sq) pulses
  obtain ⟨p,kc⟩ := plus k c
  have hp := count_add w hk hc kc
  obtain ⟨d,hD,nd,head⟩ :=
    byh_accum w data hz two four sq pulses hp e (count_one w)
  refine .inr ⟨d,hD,nd,?_⟩
  intro n u y s t hn dn total zu nn kt
  have hs := count_mul w hn hn nn
  obtain ⟨r,_,cs⟩ := cd_mul w hc hs
  obtain ⟨v,_,pt⟩ := cd_mul w hp hs
  rcases head n s v hn dn nn pt with done|⟨x,m,A,Y',hx,ex,mn,left,zA,paid⟩
  · exact .inl done
  have xn := within_trans w (be_mono w hx (bo_inside w) (am_one_right w (cd_axis w hx))
    (aq_comm w ex (cd_axis w hx))) mn
  obtain ⟨B,right⟩ := bo_exists w (bk_at_data w data hn) (rc_null am_refl) hn
  have zB := am_move w zu am_refl (bk_transfer w data hn total right) am_refl
  obtain ⟨g,yr⟩ := plus y r
  rcases byf_tail w data hc hj zj hn hx xn (early n) left right zA zB nn cs yr with done|yg
  · exact .inl done
  exact .inr (byf_peel w (an_swap w (ad_right w grp kc kt cs pt)) (an_swap w yr)
    (within_trans w paid yg))

#print axioms byh_early
#print axioms byh_push
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
