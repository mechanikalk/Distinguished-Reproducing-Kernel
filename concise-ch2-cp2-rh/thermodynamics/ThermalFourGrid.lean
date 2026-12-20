import ThermalFourRanks
import ThermalSpanDifference

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

/-- A measured grid capturing just the two contact quadrances
    necessarily captures the two outer quadrances and every point
    of the reference partition, including one. -/
theorem thermal_four_test (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (cm : rc_count Q e o m) (qt : IntrinsicSum Q q t e)
    (pu : ro_positive Q e o u) (yu : IntrinsicSum Q y u e)
    (ur : am_mul Q e o u r b) (us : am_mul Q e o u s t) (bu : IntrinsicSum Q b u t)
    (mr : am_mul Q e o m r l) (ms : am_mul Q e o m s n)
    (ul : am_mul Q e o u l a) (un : am_mul Q e o u n q)
    (um : am_mul Q e o u m v) (av : IntrinsicSum Q a v q)
    (endpt : SpanReach Q e o y e) :
    SpanReach Q e o y q ∧ SpanReach Q e o y a ∧ SpanReach Q e o y t ∧ SpanReach Q e o y b ∧
    ∀ x z, IntrinsicSum Q x z e → ro_positive Q e o z →
      ((SpanReach Q e o x b ∧ SpanReach Q e o x t) ↔ ∀ i, SpanReach Q e o y i → SpanReach Q e o x i) ∧
      ((SpanReach Q e o x b ∧ SpanReach Q e o x t) →
        SpanReach Q e o x e ∧ SpanReach Q e o x q ∧ SpanReach Q e o x a) := by
  have cr := rc_succ (count_one w) two
  have cs := rc_succ cr three
  have cl := count_mul w cm cr mr
  have cn := count_mul w cm cs ms
  have le : RadialLe Q e o q e := ⟨t,ro_product w pu.1 (roc_nonnegative w cs) us,qt⟩
  have le' : RadialLe Q e o t e := ⟨q,ro_product w pu.1 (roc_nonnegative w cn) un,an_swap w qt⟩
  have rq := (thermal_span_rank w yu pu).mpr ⟨le,n,cn,un⟩
  have rt := (thermal_span_rank w yu pu).mpr ⟨le',s,cs,us⟩
  have rb := (thermal_span_rank w yu pu).mpr
    ⟨thermal_le_trans w ⟨u,pu.1,bu⟩ le',r,cr,ur⟩
  have ra := (thermal_span_rank w yu pu).mpr
    ⟨thermal_le_trans w ⟨v,ro_product w pu.1 (roc_nonnegative w cm) um,av⟩ le,l,cl,ul⟩
  refine ⟨rq,ra,rt,rb,?_⟩
  intro x z xz pz
  have test := thermal_span_adjacent w yu pu rb rt bu xz pz
  exact ⟨test,fun pair => ⟨test.mp pair e endpt,test.mp pair q rq,test.mp pair a ra⟩⟩

/-- The common partition is an attained measurement. Its pair
    count and the entropy shift are both read at this scale. -/
theorem thermal_four_grid (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (five : IntrinsicSum Q r s k) (cm : rc_count Q e o m) (em : IntrinsicSum Q e m h)
    (sh : am_mul Q e o s h g) (pu : ro_positive Q e o u) (gu : am_mul Q e o g u e)
    (sf : am_mul Q e o s F k) :
    ∃ j x y c d R W, IntrinsicSum Q e j g ∧ ap_value Q e o x x j ∧ IntrinsicSum Q y u e ∧
      (∀ z, ap_value Q e o z z y → MatchedRows Q e o K L (SameRow Q x) z) ∧
      UnitPartition Q e o y (SpanGrid Q e o y) ∧ SpanReach Q e o y e ∧
      ProjectionCensus Q e o m h c ∧ ProjectionCensus Q e o j g R ∧
      am_mul Q e o s s d ∧ am_mul Q e o d c R ∧ am_mul Q e o g g R ∧
      rc_count Q e o W ∧ am_mul Q e o k h W ∧ am_mul Q e o g F W := by
  have cr := rc_succ (count_one w) two
  have cs := rc_succ cr three
  have ck := count_add w cr cs five
  have ch := rc_succ cm (an_swap w em)
  have cg := count_mul w cs ch sh
  have ps := ro_rise w (roc_nonnegative w cr) (ro_unit w) three
  obtain ⟨R,gg,_⟩ := am_total w (am_star_axis w (rc_self w cg)) g
  obtain ⟨j,x,y,t,cj,ej,xx,yt,_,gt,_,sphere,cover,grid⟩ :=
    thermal_lift_grid w kc lp cs ps.2 (roc_nonnegative w cm) em sh cg gg
  have tu := (am_cancel w (inverse_positive w pu (am_reverse w gu)).2 gt gu).mpr am_refl
  have yu := (ag_rows w am_refl tu am_refl).mp yt
  have rh := am_star_axis w (rc_self w ch)
  obtain ⟨c,hh,_⟩ := am_total w rh h
  obtain ⟨d,ss,_⟩ := am_total w (ad_axis w sh) s
  obtain ⟨W,hk,_⟩ := am_total w rh k
  exact ⟨j,x,y,c,d,R,W,ej,xx,yu,sphere,cover,(thermal_span_return_iff w ej yu pu gu).mpr cj,
    (thermal_census_shape w cm em hh).mpr ⟨am_refl,am_refl⟩,grid,ss,aq_quad w sh sh ss hh gg,gg,
    count_mul w ch ck hk,aq_comm w hk (am_star_axis w (rc_self w ck)),
    am_compose w (aq_comm w sh rh) sf hk⟩

#print axioms thermal_four_test
#print axioms thermal_four_grid
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
