import BMagPrimes
import BMagLocal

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

/-- Follow the original complete prime blocks. A block stays in
    place when the prime entry is live. A blank entry doubles the
    exponent and pays the whole original block in the output. -/
theorem bmag_pair (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (_nh : ¬ SameRow Q h o)
    (primes : ∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p t →
      ¬ CountDvd Q e o p h ∧ ∀ a, BUCoeff Q e o A B h p a →
        SameRow Q a o ∨ ¬ BPEven Q e o p a)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (avoid : ∀ p, CountPrime Q e o p → CountDvd Q e o p n → ¬ CountDvd Q e o p t) :
    ∃ m d y, BMagPair Q e o (BUCoeff Q e o A B h) n m d ∧
      BUCoeff Q e o A B h m y ∧ ¬ SameRow Q y o ∧ BPEven Q e o d y := by
  let F := BUCoeff Q e o A B h
  have data := (bu_reading w hA hB mask).1
  have fac : BBFactors Q e o F := bsp_factor w hA hB ((bu_mask w hA hB).2 h mask).1
    (bo_begin (n := o) am_refl)
  refine row_count_descent w (fun n => ¬ SameRow Q n o →
    (∀ p, CountPrime Q e o p → CountDvd Q e o p n → ¬ CountDvd Q e o p t) →
    ∃ m d y, BMagPair Q e o F n m d ∧ F m y ∧ ¬ SameRow Q y o ∧ BPEven Q e o d y)
    ?_ hn nn avoid
  intro n hn ih nn avoid
  rcases hs_row_cases w n e with ne|ne
  · have ee : am_mul Q e o e e n := am_move w am_one_left am_refl am_refl (am_rev ne)
    exact ⟨n,e,e,⟨hn,nn,count_one w,am_one_right w (cd_axis w hn),e,count_one w,ee,
      fun _ _ hp pe => (bp_odd_one w hp (bhc_signed pe)).elim,
      fun _ _ hp pe => (bp_odd_one w hp (bhc_signed pe)).elim⟩,
      bu_start ne am_refl,am_one_live w,e,.inl (count_one w),am_one_left⟩
  obtain ⟨p,hp,pn⟩ := count_prime_factor w hn nn ne
  obtain ⟨k,b,j,block⟩ := bx_block_exists w hn nn hp pn
  obtain ⟨hb,nb,_,_,_,_,_,drop⟩ := bx_block_info w block
  obtain ⟨_,_,pow,hj,pj,bj⟩ := block
  have nj := fun jo => pj (cd_zero w hp.1 jo)
  have jn : CountDvd Q e o j n := ⟨b,hb,aq_comm w bj (cd_axis w hj)⟩
  obtain ⟨m,d,y,⟨_,_,hd,jd,c,hc,cd,live,blank⟩,my,ny,u,hu,du⟩ :=
    ih j hj drop nj (fun q hq qj => avoid q hq (cd_trans w qj jn))
  have hm := count_mul w hj hd jd
  have nd := fun do' => nj ((am_zero w cd).mpr (.inr do'))
  have nm := aq_live w jd nj nd
  have pm : ¬ CountDvd Q e o p m := by
    intro hit
    exact pj ((count_euclid w hp hj hd jd hit).resolve_right
      (fun pd => pj (cd_trans w pd ⟨c,hc,aq_comm w cd (cd_axis w hd)⟩)))
  obtain ⟨ph,choice⟩ := primes p hp (avoid p hp pn)
  obtain ⟨a,pa⟩ := data.1 p hp.1 hp.2.1
  have local' := bmag_local w hA hB mask hp ph pa pow
  have move := fun q x (hq : CountPrime Q e o q) (qb : CountDvd Q e o q b)
    (qx : F q x) => data.2.2 p q a x hp.1 hp.2.1 (bnp_power_prime w hp pow hq qb) pa qx
  rcases choice a pa with ao|odd
  · obtain ⟨s,hs,bb⟩ := cd_mul w hb hb
    obtain ⟨v,sv,sign⟩ := local'.2 ao s bb
    have nv : ¬ SameRow Q v o := by
      intro vo
      rcases sign with vb|bv
      · exact nb (am_trans (am_rev vb) vo)
      exact nb ((rc_add_zero w vo).mp bv)
    have ev : BPEven Q e o b v := by
      rcases sign with vb|bv
      · exact bhc_signed (cd_move w (cd_self w hb) am_refl (am_rev vb))
      exact bp_even_neg w (bhc_signed (cd_self w hb)) bv
    obtain ⟨r,hr,br⟩ := ev
    obtain ⟨l,hl,bd⟩ := cd_mul w hb hd
    obtain ⟨M,hM,sm⟩ := cd_mul w hs hm
    obtain ⟨z,Mz⟩ := data.1 M hM (aq_live w sm (aq_live w bb nb nb) nm)
    obtain ⟨i,kk⟩ := (an_group w).reversible.toProbeSum.total k k
    have vy := fac p i s m M v y z hp (rpow_add w pow pow kk bb) hm pm sm sv my Mz
    obtain ⟨g,ru,_⟩ := am_total w (am_star_axis w (whole_real w hr)) u
    have cl := packet_commute w bd cd bj
    refine ⟨M,l,z,⟨hn,nn,hl,aq_quad w bb jd bj bd sm,c,hc,cl,live,?_⟩,Mz,
      aq_live w vy nv ny,g,whole_mul w hr hu ru,aq_quad w br du bd ru vy⟩
    intro q x hq ql qx
    rcases count_euclid w hq hb hd bd ql with qb|qd
    · exact am_trans (am_rev (move q x hq qb qx)) ao
    exact blank q x hq qd qx
  obtain ⟨v,bv,nv⟩ := local'.1 odd
  obtain ⟨l,hl,bc⟩ := cd_mul w hb hc
  obtain ⟨M,hM,bm⟩ := cd_mul w hb hm
  obtain ⟨z,Mz⟩ := data.1 M hM (aq_live w bm nb nm)
  have vy := fac p k b m M v y z hp pow hm pm bm bv my Mz
  have hv := data.2.1 b v hb nb bv
  obtain ⟨g,vu,_⟩ := am_total w (am_star_axis w (whole_real w hv)) u
  refine ⟨M,d,z,⟨hn,nn,hd,am_compose w bj jd bm,l,hl,am_compose w bc cd bj,?_,blank⟩,
    Mz,aq_live w vy nv ny,g,whole_mul w hv hu vu,packet_commute w vu du vy⟩
  intro q x hq ql qx xo
  rcases count_euclid w hq hb hc bc ql with qb|qc
  · have a0 := am_trans (move q x hq qb qx) xo
    exact odd ⟨o,.inl (rc_null am_refl),
      am_move w (am_zero_right w (cd_axis w hp.1)) am_refl am_refl (am_rev a0)⟩
  exact live q x hq qc qx xo

#print axioms bmag_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
