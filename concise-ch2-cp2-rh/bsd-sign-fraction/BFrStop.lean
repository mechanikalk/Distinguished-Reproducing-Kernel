import BFrStopHit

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
variable {E₀ : X → Prop}

/-- Starting from any violation of a finite cap, either the next
    comparison stops or another violation occurs at slope d t and an
    endpoint at most d m. The endpoint can decrease. What strictly
    grows is the slope, and the ratio of endpoint to slope stays
    bounded by the original witness r. -/
theorem bfr_stop (w : rw_marked Q e o f M D P)
    (src : BOData Q e o R) (dst : BOData Q e o G) (small : BCrSmall Q e o (BSmSize Q e o R))
    (hc : rc_count Q e o c) (_nc : ¬ SameRow Q c o)
    (ctrl : ∀ n k l, rc_count Q e o n → rc_count Q e o k → ¬ SameRow Q k o →
      am_mul Q e o c k l → BFrCap Q e o R n k → BFrCap Q e o G n l)
    (hd : rc_count Q e o d) (two : IntrinsicSum Q e e p) (pd : Within Q e o p d)
    (dd : am_mul Q e o d d q) (cq : am_mul Q e o c q l)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o) (hb : rc_count Q e o b) :
    ∃ a, rc_count Q e o a ∧ ¬ SameRow Q a o ∧
      ∀ n, rc_count Q e o n → BFrStop Q e o R G b d k l ∨ BFrCap Q e o R n a := by
  have hp := rc_succ (count_one w) two
  have nd : ¬ SameRow Q d o := by
    obtain ⟨z,hz,pz⟩ := pd
    intro do'
    exact ri_two_live w two (ro_proper w (roc_nonnegative w hp) (roc_nonnegative w hz)
      ((ag_rows w am_refl am_refl do').mp pz)).1
  obtain ⟨a,ha,na,early⟩ := bfr_stop_early w src hb
  refine ⟨a,ha,na,?_⟩
  intro n hn
  rcases bfr_stop_cases w src hb ha (early a ha (bo_inside w)) hn with cap|hit
  · exact .inr cap
  obtain ⟨r,u,v,hr,nr,br,_,first,ar,high⟩ := hit
  obtain ⟨j,hj,last⟩ := bfr_stop_end w src small hr nr
  let Run := fun i => ∃ t z m x y, rc_count Q e o t ∧ ¬ SameRow Q t o ∧
    Within Q e o a t ∧ Within Q e o i t ∧ am_mul Q e o r t z ∧
    rc_count Q e o m ∧ ¬ SameRow Q m o ∧ Within Q e o b m ∧ Within Q e o m z ∧
    BOScan Q e o (BSmSize Q e o R) o m x ∧ am_mul Q e o t m y ∧ Smaller Q e o y x
  have walk : BFrStop Q e o R G b d k l ∨ Run j := by
    refine rc_induct hj (fun i => BFrStop Q e o R G b d k l ∨ Run i) ?_ ?_
    · intro i io
      have ra := aq_comm w ar (cd_axis w hr)
      exact .inr ⟨a,v,r,u,v,ha,na,bo_inside w,⟨a,ha,an_swap w ((rc_add_zero w io).mpr am_refl)⟩,
        ra,hr,nr,br,be_mono w hr (be_pos w ha na) (am_one_right w (cd_axis w hr)) ra,
        first,ar,high⟩
    intro i h _ prev ih
    rcases prev with stop|⟨t,z,m,x,y,ht,nt,at',it,rt,hm,nm,bm,mz,read,tm,lt⟩
    · exact .inl stop
    obtain ⟨s,hs,dt⟩ := cd_mul w hd ht
    obtain ⟨g,hg,dm⟩ := cd_mul w hd hm
    obtain ⟨q',tt⟩ := (an_group w).reversible.toProbeSum.total t t
    have qs := be_mono w ht pd (aq_comm w ((ri_double w two).mpr tt) (cd_axis w ht))
      (aq_comm w dt (cd_axis w ht))
    have as' := within_trans w at' (within_trans w ⟨t,ht,tt⟩ qs)
    rcases bfr_stop_cases w src hb hs (early s hs as') hg with cap|other
    · obtain ⟨f',hf,_,yf⟩ := lt
      exact .inl (bfr_stop_hit w dst hc ctrl hd nd dd cq hk nk ht nt hm nm bm
        read tm ⟨f',hf,yf⟩ dt dm cap)
    obtain ⟨m',x',y',hm',nm',bm',mg,new,sm,gt⟩ := other
    obtain ⟨z',_,dz⟩ := cd_mul w hd (count_mul w hr ht rt)
    have hs' := within_trans w (bds_harmonic_add w it (be_pos w ht nt) ih tt) qs
    exact .inr ⟨s,z',m',x',y',hs,aq_live w dt nd nt,as',hs',packet_commute w dt rt dz,
      hm',nm',bm',within_trans w mg (be_mono w hd mz dm dz),new,sm,gt⟩
  rcases walk with stop|⟨t,z,m,x,y,ht,_,_,jt,rt,hm,nm,_,mz,read,tm,lt⟩
  · exact .inl stop
  exact (read_no_back w lt (last t z m x y ht jt rt hm nm mz read tm)).elim

#print axioms bfr_stop
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
