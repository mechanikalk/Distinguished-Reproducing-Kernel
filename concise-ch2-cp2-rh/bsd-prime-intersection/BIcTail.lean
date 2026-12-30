import BIcHold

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

/-- A successful test at this depth gives a single radius that also
    covers the finite initial part at precision one. -/
theorem bic_bound (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (small : BCrSmall Q e o G) (thin : BOThin Q e o G) :
    ∃ r, rc_count Q e o r ∧ ¬ SameRow Q r o ∧
      ∀ n z, rc_count Q e o n → BOTotal Q e o G n z → BEBox Q e o e r n z := by
  obtain ⟨b,hb,late⟩ := (be_after w).mp thin e (count_one w) (am_one_live w)
  obtain ⟨c,bc⟩ := (an_group w).reversible.toProbeSum.total b e
  obtain ⟨r,hr,nr,early⟩ := bic_radius w (bic_start w data small) c (rc_succ hb bc) (roc_live w hb bc)
  refine ⟨r,hr,nr,?_⟩
  intro n z hn read
  rcases hs_row_cases w n o with no|nn
  · exact be_blank w (count_one w) hr no read
  obtain ⟨v,hv,nb|bn⟩ := rc_distance w hn hb
  · exact early n z hn (within_trans w ⟨v,hv,nb⟩ ⟨e,count_one w,bc⟩) read
  exact be_more w hn (be_pos w hr nr) (late n z hn nn ⟨v,hv,bn⟩ read)

/-- The length threshold precedes every choice of primes and the
    endpoint. The intersection is small even below the second cutoff.
    Beyond it, the complementary sum is small too. -/
theorem bic_tail (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (ds : IntrinsicSum Q d e s)
    (gap : BMvGap Q e o A B h d s t)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (thin : BOThin Q e o G) (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o) :
    ∃ l b, rc_count Q e o l ∧ rc_count Q e o b ∧
      ∀ j u, BIcProduct Q e o t j u → Within Q e o l j →
      (∀ H n z, BORepeat Q e o (BFsKeep Q o (CountDvd Q e o u) (BUCoeff Q e o A B h)) i H →
        rc_count Q e o n → BOTotal Q e o H n z → BEBox Q e o k e n z) ∧
      ∀ I n y, BORepeat Q e o (BFsKeep Q o (fun v => ¬ CountDvd Q e o u v) (BUCoeff Q e o A B h)) i I →
        rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n →
        BOTotal Q e o I n y → BEBox Q e o k e n y := by
  have data := (bu_reading w hA hB mask).1
  have src := (bo_layer w data path).2
  have hh := ((bu_mask w hA hB).2 h mask).1
  have one := count_one w
  obtain ⟨r,hr,nr,bound⟩ := bic_bound w src (bcv_first w hA hB mask nh path) thin
  obtain ⟨q,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have hq := rc_succ one two
  have nq := ri_two_live w two
  obtain ⟨a,ha,qk⟩ := cd_mul w hq hk
  obtain ⟨l,hl,all⟩ := bic_all w hA hB hh hd nd ds gap path hr nr bound ha
  obtain ⟨b,hb,late⟩ := (be_after w).mp thin a ha (aq_live w qk nq nk)
  refine ⟨l,b,hl,hb,?_⟩
  intro j u prod lj
  have hu := (bic_data w prod).2.1
  have ok := bic_test w hu
  constructor
  · intro H n z part hn read
    have out := (bo_layer w (bfs_keep w data ok) part).2
    exact be_shrink w hq nq hk one hn (bo_signed w (bo_sum_data w out) read) qk
      (all j u H n z prod lj part hn read)
  intro I n y rest hn nn bn other
  have dst := (bo_layer w (bfs_keep w data (bfs_neg ok)) rest).2
  obtain ⟨x,total⟩ := (bo_sum_data w (bo_sum_data w src)).1 n hn nn
  obtain ⟨H,z,part,read,add⟩ := bic_parts w data path hu rest hn nn total other
  exact be_reduce w hq nq hk one hn (bo_signed w (bo_sum_data w dst) other) qk
    (am_one_right w (cd_axis w hq))
    (be_diff w ha one one (late n x hn nn bn total) (all j u H n z prod lj part hn read)
      (an_swap w add) two)

#print axioms bic_bound
#print axioms bic_tail
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
