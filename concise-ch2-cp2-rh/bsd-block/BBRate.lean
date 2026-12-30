import BAReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop} {F G : X → X → Prop}
variable {e o f p r s j : X}

/-- Compare the weights of every two consecutive powers of p,
    starting with the weight of the unit. -/
def BBRate (Q : X → X → Prop) (e o p r : X) (G : X → X → Prop) : Prop :=
  ∀ k d b x y t, rpow_at Q e o p k d → am_mul Q e o p d b →
    BLWeight Q e o G d x → BLWeight Q e o G b y → am_mul Q e o r x t →
    rc_count Q e o x ∧ Within Q e o t y

/-- The new weight at p times d is the old one there less the old
    weight at d. It still covers r copies of the old weight at d. -/
theorem bb_rate_pass (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (unit : G e e) (hp : CountPrime Q e o p) (hr : rc_count Q e o r)
    (rs : IntrinsicSum Q r e s) (rate : BBRate Q e o p s G) :
    BBRate Q e o p r (BODiv Q e o G) := by
  have old := bl_data w data
  have next := bl_data w (bo_repeat_data w data)
  have step : ∀ k d b u v y t, rpow_at Q e o p k d → am_mul Q e o p d b →
      BLWeight Q e o G d u → BLWeight Q e o G b v →
      BLWeight Q e o (BODiv Q e o G) b y → am_mul Q e o r u t →
      (rc_count Q e o y ∧ Within Q e o y v) ∧ Within Q e o t y := by
    intro k d b u v y t power pd du bv by' ru
    obtain ⟨z,su,_⟩ := am_total w (cd_axis w (rc_succ hr rs)) u
    obtain ⟨hu,bound⟩ := rate k d b u v z power pd du bv su
    have yu := an_swap w (bl_power w data unit hp power pd du by' bv)
    have ty := be_skip w (ad_right w (an_group w) rs ru am_one_left su) yu bound
    obtain ⟨a,ha,ta⟩ := id ty
    exact ⟨⟨count_add w (count_mul w hr hu ru) ha ta,u,hu,yu⟩,ty⟩
  intro k d b x y t power pd dx by' rx
  obtain ⟨hd,nd⟩ := tally_input w ((multiplicity_power w hp power p).1 am_refl)
  obtain ⟨u,du⟩ := old.1 d hd nd
  obtain ⟨v,bv⟩ := old.1 b (count_mul w hp.1 hd pd) (aq_live w pd hp.2.1 nd)
  have lower : rc_count Q e o x ∧ Within Q e o x u := by
    refine rpow_induct power (fun _ a => ∀ i j, BLWeight Q e o (BODiv Q e o G) a i →
      BLWeight Q e o G a j → rc_count Q e o i ∧ Within Q e o i j) ?_ ?_ x u dx du
    · intro _ a _ ae i j ai aj
      have one := count_one w
      have live := am_one_live w
      have ei := next.2.2 e a e i one live (am_rev ae) (bl_weight_one w) ai
      have ej := old.2.2 e a e j one live (am_rev ae) (bl_weight_one w) aj
      exact ⟨count_move w one ei,o,rc_null am_refl,
        (rc_add_zero w am_refl).mpr (am_trans (am_rev ei) ej)⟩
    intro l _ a c prev _ _ pa i j ci cj
    obtain ⟨ha,na⟩ := tally_input w ((multiplicity_power w hp prev p).1 am_refl)
    obtain ⟨z,az⟩ := old.1 a ha na
    obtain ⟨m,rz,_⟩ := am_total w (cd_axis w hr) z
    exact (step l a c z j i m prev pa az cj ci rz).1
  obtain ⟨m,ru,_⟩ := am_total w (cd_axis w hr) u
  exact ⟨lower.1,within_trans w (be_mono w hr lower.2 rx ru)
    (step k d b u v y m power pd du bv by' ru).2⟩

/-- A chain of j divisor passes spends j units of the initial rate. -/
theorem bb_rate (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (unit : F e e) (hp : CountPrime Q e o p) (hr : rc_count Q e o r)
    (path : BORepeat Q e o F j G) (rj : IntrinsicSum Q r j s)
    (rate : BBRate Q e o p s F) : BBRate Q e o p r G := by
  refine (path (fun i H => BOData Q e o H ∧ H e e ∧
    ∀ a, rc_count Q e o a → IntrinsicSum Q a i s → BBRate Q e o p a H) ?_ ?_).2.2 r hr rj
  · intro i io
    refine ⟨data,unit,?_⟩
    intro a _ ai k d b x y t power pd dx by' ax
    exact rate k d b x y t power pd dx by'
      (am_move w ax ((rc_add_zero w io).mp ai) am_refl am_refl)
  rintro i l H ⟨src,one,ih⟩ il
  refine ⟨bo_repeat_data w src,bo_initial w (cd_self w (count_one w)) one,?_⟩
  intro a ha al
  obtain ⟨b,ab⟩ := (an_group w).reversible.toProbeSum.total a e
  exact bb_rate_pass w src one hp ha ab
    (ih b (rc_succ ha ab) (defect_assoc w ab (an_swap w il) al))

#print axioms BBRate
#print axioms bb_rate_pass
#print axioms bb_rate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
