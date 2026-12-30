import BXdSplit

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

/-- The same cutoff works for every period t. The number of divisors
    of t seen through n, weighted by the surviving fraction of t, is
    eventually below any prescribed reciprocal count. -/
theorem bxd_count (w : rw_marked Q e o f M D P) (hk : rc_count Q e o k) :
    ∃ b, rc_count Q e o b ∧ ∀ n t m s,
      rc_count Q e o n → Within Q e o b n → rc_count Q e o t → ¬ SameRow Q t o →
      BOScan Q e o (BSpRough Q e o t (BAOnes Q e)) o t m →
      BOScan Q e o (BFsKeep Q o (fun d => CountDvd Q e o d t) (BAOnes Q e)) o n s →
      ∀ x y z, am_mul Q e o k s x → am_mul Q e o m x y → am_mul Q e o t n z →
        Within Q e o y z := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨j,kk⟩ := plus k k
  have hj := count_add w hk hk kk
  obtain ⟨u,v,b,hu,nu,_,scan,jv,bu⟩ := bmc_period w (count_one w) (am_one_live w) hj
  refine ⟨u,hu,?_⟩
  intro n t m s hn un ht nt read divs x y z ks mx tn
  obtain ⟨a,r,c,d,ha,na,hr,nr,ar,cd,left,right,keep,avoid⟩ := bxd_split w ht nt hu nu scan
  have hm := (bge_scan w ht nt read).1
  have hc := (bge_scan w ha na left).1
  have hd := (bge_scan w hr nr right).1
  have hs : rc_count Q e o s := by
    refine bsz_div_scan w ?_ divs
    rintro i h _ _ (⟨_,he⟩|⟨_,ho⟩)
    · exact count_move w (count_one w) (am_rev he)
    exact rc_null ho
  obtain ⟨A,B,am,tc,AB⟩ := bxd_compare w ht nt ha na read left keep
  have rn := within_trans w
    (divisor_within w hr nu ⟨a,ha,aq_comm w ar (cd_axis w hr)⟩) un
  obtain ⟨l,nn⟩ := plus n n
  obtain ⟨C,hC,rs⟩ := cd_mul w hr hs
  obtain ⟨E,_,dl⟩ := cd_mul w hd (count_add w hn hn nn)
  have CE := bxd_bound w ht hr nr avoid right hn rn divs nn rs dl
  -- Move the factor two in the rounded bound to the fixed multiplier.
  obtain ⟨two,ee⟩ := plus e e
  obtain ⟨g,hg,jd⟩ := cd_mul w hj hd
  obtain ⟨p,_,kp⟩ := cd_mul w hk hC
  obtain ⟨q,hq,ng⟩ := cd_mul w hn hg
  obtain ⟨i,_,kd⟩ := cd_mul w hk hd
  obtain ⟨h,_,dn⟩ := cd_mul w hd hn
  have kt := aq_comm w ((ri_double w ee).mpr kk) (cd_axis w hk)
  have jh := bhc_assoc w jd dn (aq_comm w ng (cd_axis w hg))
  have kE := bhc_assoc w kd dl (bop_grid w kt dn kd ((ri_double w ee).mpr nn) jh)
  have pq := be_mono w hk CE kp kE
  -- Multiply both comparisons and cancel the positive fixed period.
  have hy := count_mul w hm (count_mul w hk hs ks) mx
  have hz := count_mul w ht hn tn
  obtain ⟨i₁,_,uy⟩ := cd_mul w hu hy
  obtain ⟨i₂,_,zb⟩ := cd_mul w hz (count_mul w hj (count_mul w hc hd cd) jv)
  obtain ⟨i₃,_,zu⟩ := cd_mul w hz hu
  have Ap := bop_grid w ar mx am (packet_commute w ks rs kp) uy
  have Bq := bop_grid w tn (packet_commute w jd cd jv) tc ng zb
  have hA := count_mul w ha hm am
  obtain ⟨i₄,_,Aq⟩ := cd_mul w hA hq
  have mid := within_trans w (be_mono w hA pq Ap Aq)
    (be_mono w hq AB (aq_comm w Aq (cd_axis w hq)) (aq_comm w Bq (cd_axis w hq)))
  exact be_order w hu nu hy hz uy (aq_comm w zu (cd_axis w hu))
    (within_trans w mid (be_mono w hz bu zb zu))

#print axioms bxd_count
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
