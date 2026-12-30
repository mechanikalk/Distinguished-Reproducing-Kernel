import BCvRare
import BCvLift
import BCvSparse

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

/-- Charge a miss of each new set of primes once. The accumulated
    charge is small on every late scan. A zero charge gives the bound
    even on a different index which retains all the selected factors.
    This is what permits removal of a whole prime power at the next step. -/
theorem bcv_iterate (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (fac : BBFactors Q e o G)
    (linear : ∀ n x, rc_count Q e o n → ¬ SameRow Q n o → G n x → Box Q e o x n)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (ds : IntrinsicSum Q d e s)
    (hh : rc_count Q e o h) (nh : ¬ SameRow Q h o)
    (saving : ∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p h →
      ∀ n x z l, rc_count Q e o n → ¬ SameRow Q n o → CountDvd Q e o p n → G n x →
        am_mul Q e o s x z → am_mul Q e o d n l → Box Q e o z l)
    (hi : rc_count Q e o i) :
    ∀ j k, IntrinsicSum Q d i j → rc_count Q e o k →
      ∃ m R, rc_count Q e o m ∧ ¬ SameRow Q m o ∧ CountDvd Q e o h m ∧
        BCvRare Q e o R k ∧
        ∀ n u q x y r, rc_count Q e o n → ¬ SameRow Q n o → R n u → SameRow Q u o →
          rc_count Q e o q → ¬ SameRow Q q o →
          (∀ p, CountPrime Q e o p → CountDvd Q e o p n → CountDvd Q e o p m →
            CountDvd Q e o p q) →
          G q x → am_mul Q e o j x y → am_mul Q e o d q r → Box Q e o y r := by
  refine rc_induct hi (fun i => ∀ j k, IntrinsicSum Q d i j → rc_count Q e o k →
      ∃ m R, rc_count Q e o m ∧ ¬ SameRow Q m o ∧ CountDvd Q e o h m ∧
        BCvRare Q e o R k ∧
        ∀ n u q x y r, rc_count Q e o n → ¬ SameRow Q n o → R n u → SameRow Q u o →
          rc_count Q e o q → ¬ SameRow Q q o →
          (∀ p, CountPrime Q e o p → CountDvd Q e o p n → CountDvd Q e o p m →
            CountDvd Q e o p q) →
          G q x → am_mul Q e o j x y → am_mul Q e o d q r → Box Q e o y r) ?_ ?_
  · intro i io j k dij hk
    obtain ⟨R,rare,_⟩ := bcv_rare_zero w hk
    refine ⟨h,R,hh,nh,⟨e,count_one w,am_one_right w (cd_axis w hh)⟩,rare,?_⟩
    intro n u q x y r _ _ _ _ hq nq _ qx jx dq
    have dx := am_move w jx (am_rev ((rc_add_zero w io).mp dij)) am_refl am_refl
    exact bq_box_mul w (be_self w hd) (linear q x hq nq qx) dx dq
  intro i a hi prev ia b k dab hk
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨j,dij⟩ := plus d i
  obtain ⟨l,kk⟩ := plus k k
  have hl := count_add w hk hk kk
  obtain ⟨m,R,hm,nm,div,rare,old⟩ := prev j l dij hl
  obtain ⟨t,c,ht,nt,avoid,hc,bound⟩ := bcv_sparse w hl hm nm
  have next : BCvRare Q e o (BSpRough Q e o t (BAOnes Q e)) l := by
    refine ⟨bsp_rough_data w (ba_ones w) ht nt,?_,c,hc,bound⟩
    rintro _ _ _ _ (⟨_,yo⟩|⟨_,ye⟩)
    · exact rc_null yo
    exact count_move w (count_one w) (am_rev ye)
  obtain ⟨T,rare',both⟩ := bcv_rare_add w hk kk rare next
  obtain ⟨g,hg,mt⟩ := cd_mul w hm ht
  have mg : CountDvd Q e o m g := ⟨t,ht,mt⟩
  have tg : CountDvd Q e o t g := ⟨m,hm,aq_comm w mt (cd_axis w ht)⟩
  refine ⟨g,T,hg,aq_live w mt nm nt,cd_trans w div mg,rare',?_⟩
  intro n u q x y r hn nn nu uo hq nq same qx bx dr
  obtain ⟨z,v,nz,nv,zo,vo⟩ := both n u hn nn nu uo
  have hit : ¬ BSpAvoid Q e o t q := by
    intro clean
    rcases nv with ⟨bad,_⟩|⟨_,ve⟩
    · exact bad (fun p hp pn pt => clean p hp (same p hp pn (cd_trans w pt tg)) pt)
    exact am_one_live w (am_trans (am_rev ve) vo)
  refine bcv_lift w data fac hd nd ds (count_add w hd hi dij) ⟨i,hi,dij⟩
    (defect_assoc w dij ia dab) hm ht nt avoid hq nq hit ?_ ?_ qx bx dr
  · intro p m a z l hp pt
    exact saving p hp (fun ph => avoid p hp pt (cd_trans w ph div)) m a z l
  intro q' a z v hq' nq' retain
  exact old n _ q' a z v hn nn nz zo hq' nq'
    (fun p hp pn pm => retain p hp (same p hp pn (cd_trans w pm mg)) pm)

#print axioms bcv_iterate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
