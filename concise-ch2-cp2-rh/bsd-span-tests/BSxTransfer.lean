import BSxIn
import BSxOut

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

/-- For a given precision k choose one cutoff before the
    ordinate, both lists, both primes and both observed positions.
    At any such ordinate, one wide test at 32k controls the total
    at 2k, which controls every test at k on this same layer. -/
theorem bsx_transfer (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e j) (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (next : BORepeat Q e o (BUCoeff Q e o A B h) l H)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o) :
    ∃ m r s i E b, am_mul Q e o j k m ∧ am_mul Q e o j m r ∧ am_mul Q e o j j s ∧
      am_mul Q e o s r i ∧ am_mul Q e o i j E ∧ rc_count Q e o b ∧
      ∀ c, rc_count Q e o c → ¬ SameRow Q c o → Within Q e o b c →
        ∃ u y t, BOTotal Q e o H c u ∧ am_mul Q e o m u y ∧ am_mul Q e o c c t ∧
        ((∀ F p a n d q v x g z, BPtGap Q e o A B h F H c p a n d →
          am_mul Q e o j d q → Within Q e o p q → BKAt Q e o H n p v →
          am_mul Q e o d v x → am_mul Q e o E x g → am_mul Q e o n n z → Box Q e o g z →
          Box Q e o y t) ∧
        (Box Q e o y t →
          ∀ F p a n d v x g z, BPtGap Q e o A B h F H c p a n d → BKAt Q e o H n p v →
            am_mul Q e o d v x → am_mul Q e o k x g → am_mul Q e o n n z → Box Q e o g z)) := by
  have data := (bo_layer w (bu_reading w hA hB mask).1 next).2
  have small := bcv_first w hA hB mask nh next
  have hj := rc_succ (count_one w) two
  obtain ⟨m,hm,jk⟩ := cd_mul w hj hk
  obtain ⟨r,hr,jm⟩ := cd_mul w hj hm
  obtain ⟨s,hs,jj⟩ := cd_mul w hj hj
  obtain ⟨i,hi,sr⟩ := cd_mul w hs hr
  obtain ⟨E,_,ij⟩ := cd_mul w hi hj
  obtain ⟨a,ha,first⟩ := bsx_in (A:=A) (B:=B) (h:=h) w data small two hm
    (aq_live w jk (ri_two_live w two) nk) jm jj sr ij
  obtain ⟨d,hd,last⟩ := bsx_out (A:=A) (B:=B) (h:=h) w data small two hk nk jk
  obtain ⟨b,hb,both⟩ := bb_middle_after w ha hd
  refine ⟨m,r,s,i,E,b,jk,jm,jj,sr,ij,hb,?_⟩
  intro c hc nc bc
  obtain ⟨u,total⟩ := bo_exists w (bo_sum_data w data) (rc_null am_refl) hc
  obtain ⟨y,mu,_⟩ := am_total w (cd_axis w hm) u
  obtain ⟨t,_,cc⟩ := cd_mul w hc hc
  refine ⟨u,y,t,total,mu,cc,?_⟩
  obtain ⟨ac,dc,_⟩ := both c bc
  exact ⟨first c u y t hc nc ac total mu cc,last c u y t hc nc dc total mu cc⟩

#print axioms bsx_transfer
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
