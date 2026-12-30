import OPPureTailRestore

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- If σ(m)=r^k v with r missing v and v≤2^t, a divisor with
    pure r-power reading retains all but at most t prime rows.
    The inequality is stated at any requested lower cutoff h. -/
theorem op_pure_tail (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hr : CountPrime Q e o r) (pow : rpow_at Q e o r k a)
    (hv : rc_count Q e o v) (rv : ¬ CountDvd Q e o r v)
    (base : DivisorRead Q e o m c s) (av : am_mul Q e o a v s)
    (full : rpow_at Q e o d t z) (low : Within Q e o v z)
    (hh : rc_count Q e o h) (sum : IntrinsicSum Q h t g) (many : ¬ OPFew Q e o m g) :
    ∃ C l U i, CountDvd Q e o C m ∧ DivisorRead Q e o C l U ∧ CountDvd Q e o U a ∧
      rpow_at Q e o r i U ∧ ¬ OPFew Q e o C h := by
  refine rpow_induct full (fun t z => ∀ k a v m c s g, rpow_at Q e o r k a →
    rc_count Q e o v → (¬ CountDvd Q e o r v) → DivisorRead Q e o m c s →
    am_mul Q e o a v s → Within Q e o v z → IntrinsicSum Q h t g → (¬ OPFew Q e o m g) →
    ∃ C l U i, CountDvd Q e o C m ∧ DivisorRead Q e o C l U ∧ CountDvd Q e o U a ∧
      rpow_at Q e o r i U ∧ ¬ OPFew Q e o C h)
    ?_ ?_ k a v m c s g pow hv rv base av low sum many
  · intro t z to' ze k a v m c s g pow hv rv base av low sum many
    obtain ⟨b,hb,be⟩ := (rc_cases hv).resolve_left fun vo => rv (cd_zero w hr.1 vo)
    have vz := within_trans w low ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr ze⟩
    have ve := count_bound_antisymm w vz ⟨b,hb,an_swap w be⟩
    exact op_pure_tail_unit w pow base av hv ve (rc_null to') sum many
  intro j t y z prev ih jt dy k a v m c s g pow hv rv base av low sum many
  have hj := rpow_count prev
  rcases hs_row_cases w v e with ve|ne
  · exact op_pure_tail_unit w pow base av hv ve (rc_succ hj jt) sum many
  obtain ⟨q,i,Y,R,_,_,l,V,_,u,b,x,B,A,hq,ti,ni,qi,yr,free,_,rest,_,_,_,_,
    hu,ru,_,xb,pb,px,_,uA,uy⟩ := op_share_donor w two hr pow hv rv ne base
      (aq_comm w av (cd_axis w hv)) jt prev (rpow_succ prev jt dy) low
  have hR := (count_read_counts w rest.2).1
  obtain ⟨J,hj'⟩ := (an_group w).reversible.toProbeSum.total h j
  have more : ¬ OPFew Q e o R J := fun few => many
    (op_tail_restore w hq ((multiplicity_support w hq ti).mpr ni) qi hR yr free rest few
      (count_add w hh hj hj') ((rc_add_step w jt hj').mp sum))
  obtain ⟨C,l',U,i',cr,read,ua,pi',large⟩ := ih x A u R l V J px hu ru rest
    (aq_comm w uA (cd_axis w (op_period_power_count w hr.1 px))) uy hj' more
  have cm := cd_trans w cr ⟨Y,op_period_power_count w hq.1 qi,aq_comm w yr (cd_axis w hR)⟩
  have up := cd_trans w ua ⟨B,op_period_power_count w hr.1 pb,(rpow_add_iff w px pb xb).mp pow⟩
  exact ⟨C,l',U,i',cm,read,up,pi',large⟩

#print axioms op_pure_tail
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
