import BWnShiftLift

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
variable {F G R : X → X → Prop} {A B h g : X}

/-- Fix the requested magnification j and rarity scale k independently.
    When the accumulated charge vanishes, the saving transfers to any
    index retaining the primes shared with the final support. -/
theorem bwn_shift_iterate (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (fac : BBFactors Q e o G)
    (hc : rc_count Q e o c) (linear : BGrLinear Q e o c G)
    (dc : am_mul Q e o d c g)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (ds : IntrinsicSum Q d e s)
    (hh : rc_count Q e o h) (nh : ¬ SameRow Q h o)
    (saving : ∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p h →
      ∀ i m x y z, rpow_at Q e o p i m → ¬ SameRow Q i o → G m x →
        am_mul Q e o s x y → am_mul Q e o d m z → Box Q e o y z)
    (hi : rc_count Q e o i) :
    ∀ j k, IntrinsicSum Q d i j → rc_count Q e o k →
      ∃ m R, rc_count Q e o m ∧ ¬ SameRow Q m o ∧ CountDvd Q e o h m ∧
        BCvRare Q e o R k ∧
        ∀ n u q x y r, rc_count Q e o n → ¬ SameRow Q n o → R n u → SameRow Q u o →
          rc_count Q e o q → ¬ SameRow Q q o →
          (∀ p, CountPrime Q e o p → CountDvd Q e o p n → CountDvd Q e o p m →
            CountDvd Q e o p q) →
          G q x → am_mul Q e o j x y → am_mul Q e o g q r → Box Q e o y r := by
  refine rc_induct hi (fun i => ∀ j k, IntrinsicSum Q d i j → rc_count Q e o k →
      ∃ m R, rc_count Q e o m ∧ ¬ SameRow Q m o ∧ CountDvd Q e o h m ∧
        BCvRare Q e o R k ∧
        ∀ n u q x y r, rc_count Q e o n → ¬ SameRow Q n o → R n u → SameRow Q u o →
          rc_count Q e o q → ¬ SameRow Q q o →
          (∀ p, CountPrime Q e o p → CountDvd Q e o p n → CountDvd Q e o p m →
            CountDvd Q e o p q) →
          G q x → am_mul Q e o j x y → am_mul Q e o g q r → Box Q e o y r) ?_ ?_
  · intro i io j k dij hk
    obtain ⟨R,rare,_⟩ := bcv_rare_zero w hk
    refine ⟨h,R,hh,nh,⟨e,count_one w,am_one_right w (cd_axis w hh)⟩,rare,?_⟩
    intro n u q x y r _ _ _ _ hq nq _ qx jx dq
    have dx := am_move w jx (am_rev ((rc_add_zero w io).mp dij)) am_refl am_refl
    obtain ⟨v,_,cq⟩ := cd_mul w hc hq
    exact bq_box_mul w (be_self w hd) (linear q x v hq nq qx cq) dx (bhc_assoc w dc cq dq)
  intro i a hi prev ia b k dab hk
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨j,dij⟩ := plus d i
  obtain ⟨l,kk⟩ := plus k k
  have hl := count_add w hk hk kk
  obtain ⟨m,R,hm,nm,div,rare,old⟩ := prev j l dij hl
  obtain ⟨t,c',ht,nt,avoid,hc',bound⟩ := bcv_sparse w hl hm nm
  have next : BCvRare Q e o (BSpRough Q e o t (BAOnes Q e)) l := by
    refine ⟨bsp_rough_data w (ba_ones w) ht nt,?_,c',hc',bound⟩
    rintro _ _ _ _ (⟨_,yo⟩|⟨_,ye⟩)
    · exact rc_null yo
    exact count_move w (count_one w) (am_rev ye)
  obtain ⟨T,rare',both⟩ := bcv_rare_add w hk kk rare next
  obtain ⟨g',hg,mt⟩ := cd_mul w hm ht
  have mg : CountDvd Q e o m g' := ⟨t,ht,mt⟩
  have tg : CountDvd Q e o t g' := ⟨m,hm,aq_comm w mt (cd_axis w ht)⟩
  refine ⟨g',T,hg,aq_live w mt nm nt,cd_trans w div mg,rare',?_⟩
  intro n u q x y r hn nn nu uo hq nq same qx bx dr
  obtain ⟨z,v,nz,nv,zo,vo⟩ := both n u hn nn nu uo
  have hit : ¬ BSpAvoid Q e o t q := by
    intro clean
    rcases nv with ⟨bad,_⟩|⟨_,ve⟩
    · exact bad (fun p hp pn pt => clean p hp (same p hp pn (cd_trans w pt tg)) pt)
    exact am_one_live w (am_trans (am_rev ve) vo)
  refine bwn_shift_lift w data fac hd nd ds hc dc (count_add w hd hi dij) ⟨i,hi,dij⟩
    (defect_assoc w dij ia dab) ht nt avoid hq nq hit ?_ ?_ qx bx dr
  · intro p hp pt
    exact saving p hp (fun ph => avoid p hp pt (cd_trans w ph div))
  intro q' a z v hq' nq' retain
  exact old n _ q' a z v hn nn nz zo hq' nq'
    (fun p hp pn pm => retain p hp (same p hp pn (cd_trans w pm mg)) pm)

#print axioms bwn_shift_iterate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
