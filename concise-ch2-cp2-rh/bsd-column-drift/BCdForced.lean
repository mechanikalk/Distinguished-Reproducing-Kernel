import BPgCancel
import BPgAdd
import BNpPowerRows
import BSpRough
import BFsSplit

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f k n r t : X} {F G : X → X → Prop}

/-- Among the inputs avoiding the primes of t, retain the unit and
    those inputs with at least two distinct prime divisors. -/
def BCdRest (Q : X → X → Prop) (e o t : X) (G : X → X → Prop) (n r : X) : Prop :=
  BOTotal Q e o (BODiv Q e o
    (BFsKeep Q o (fun m => ¬ BNpPower Q e o m) (BSpRough Q e o t G))) n r

theorem bcd_power_test (w : rw_marked Q e o f M D P) :
    BFsTest Q e o (BNpPower Q e o) := by
  refine ⟨fun _ hn nn => bnp_power_cases w hn nn,?_⟩
  intro n m _ _ nm
  exact ⟨bnp_power_move w nm,bnp_power_move w (am_rev nm)⟩

theorem bcd_rest (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) (hn : rc_count Q e o n) :
    ∃ r, BCdRest Q e o t G n r := by
  have rest := bfs_keep w (bsp_rough_data w data ht nt) (bfs_neg (bcd_power_test w))
  exact bo_exists w (bo_sum_data w (bo_repeat_data w rest)) (rc_null am_refl) hn

/-- At each positive input the two tests keep complementary readings.
    The divisor scan and both ordinary scans preserve their sum. -/
theorem bcd_parts (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) (hn : rc_count Q e o n)
    (rest : BCdRest Q e o t G n r) :
    ∃ x y, BOTotal Q e o (BODiv Q e o (BSpRough Q e o t G)) n x ∧
      BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t G))) n y ∧
      IntrinsicSum Q y r x := by
  have ho : rc_count Q e o o := rc_null am_refl
  have cut := bsp_rough_data w data ht nt
  have test := bcd_power_test w
  have left := bfs_keep w cut test
  have right := bfs_keep w cut (bfs_neg test)
  obtain ⟨x,full⟩ := bo_exists w (bo_sum_data w (bo_repeat_data w cut)) ho hn
  obtain ⟨y,part⟩ := bo_exists w (bo_sum_data w (bo_repeat_data w left)) ho hn
  exact ⟨x,y,full,part,bpg_total_add w (bo_repeat_data w left) (bo_repeat_data w right)
    (bo_repeat_data w cut) (bpg_div_add w left right cut (bfs_add w cut test))
      n y r x hn part rest full⟩

/-- If both totals after the exclusion fade, the rest loses at least k squares
    wherever the retained powers gain k + 2 squares beyond the common
    cutoff. Both differences use the same exclusion and endpoint. -/
theorem bcd_forced (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (dst : BOData Q e o G)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (growth : ∀ k, rc_count Q e o k → ∃ b, rc_count Q e o b ∧
      ∀ n x y u z p, rc_count Q e o n → Within Q e o b n →
        BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t F))) n x →
        BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t G))) n y →
        am_mul Q e o n n u → am_mul Q e o k u z → IntrinsicSum Q x z p → Within Q e o p y)
    (thin : BOThin Q e o (BODiv Q e o (BSpRough Q e o t F)))
    (next : BOThin Q e o (BODiv Q e o (BSpRough Q e o t G)))
    (hk : rc_count Q e o k) :
    ∃ b, rc_count Q e o b ∧ ∀ n r s u z p, rc_count Q e o n → Within Q e o b n →
      BCdRest Q e o t F n r → BCdRest Q e o t G n s →
      am_mul Q e o n n u → am_mul Q e o k u z → IntrinsicSum Q s z p →
      Within Q e o p r := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨l,ke⟩ := plus k e
  obtain ⟨m,le⟩ := plus l e
  have hm := rc_succ (rc_succ hk ke) le
  obtain ⟨b,hb,large⟩ := growth m hm
  obtain ⟨j,hj,bound⟩ := bpg_cancel_bound w thin next (count_one w) (am_one_live w) hk ke le
  obtain ⟨q,bj⟩ := plus b j
  refine ⟨q,count_add w hb hj bj,?_⟩
  intro n r s u z p hn qn old new nn ku sz
  obtain ⟨x,a,first,left,ar⟩ := bcd_parts w src ht nt hn old
  obtain ⟨y,c,last,right,cs⟩ := bcd_parts w dst ht nt hn new
  obtain ⟨v,_,mu⟩ := cd_mul w hm (count_mul w hn hn nn)
  obtain ⟨d,av⟩ := plus a v
  have dc := large n a c u v d hn (within_trans w ⟨j,hj,bj⟩ qn) left right nn mu av
  obtain ⟨g,ag⟩ := grp.reversible.onto a c
  have vg := be_skip w (an_swap w av) (an_swap w ag) dc
  obtain ⟨h,xg⟩ := plus x g
  obtain ⟨i,yr⟩ := plus y r
  have hs := bp_swap w cs yr (bp_swap w ar xg ag)
  exact bound n x y u v g g h s i r z hn (within_trans w ⟨b,hb,an_swap w bj⟩ qn)
    first last nn mu vg am_one_left xg hs yr ku p sz

#print axioms BCdRest
#print axioms bcd_power_test
#print axioms bcd_rest
#print axioms bcd_parts
#print axioms bcd_forced
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
