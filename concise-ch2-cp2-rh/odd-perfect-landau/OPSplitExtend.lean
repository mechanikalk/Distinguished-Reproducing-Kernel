import OPSplitDouble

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

/-- Carry a full factorial, a multiplier for every split and an
    endpoint between n and twice n. The endpoint need not be chosen
    again when the requested interval grows by a single count. -/
def OPSplitStage (Q : X → X → Prop) (e o d n : X) : Prop :=
  ∃ m g c i h, OPFact Q e o m g ∧ rc_count Q e o c ∧ (¬ SameRow Q c o) ∧
    OPSplitCover Q e o m g c ∧ Within Q e o n m ∧
    (∀ j, IntrinsicSum Q n n j → Within Q e o m j) ∧
    IntrinsicSum Q m m i ∧ rpow_at Q e o d i h ∧ Within Q e o c h

theorem op_split_stage (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hn : rc_count Q e o n)
    (nn : ¬ SameRow Q n o) : OPSplitStage Q e o d n := by
  have one := count_one w
  have hd := rc_succ one two
  have self : ∀ a b, SameRow Q a b → Within Q e o a b :=
    fun _ _ ab => ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr ab⟩
  refine rc_induct hn (fun i => (¬ SameRow Q i o) → OPSplitStage Q e o d i)
    (fun _ io ni => (ni io).elim) ?_ nn
  intro a b ha ih ab _
  have hb := rc_succ ha ab
  have step : Within Q e o a b := ⟨e,one,ab⟩
  rcases hs_row_cases w a o with ao|na
  · have be := am_rev ((rc_add_zero w ao).mp (an_swap w ab))
    obtain ⟨g,first⟩ := op_fact_exists w one
    obtain ⟨h,_,dh,_⟩ := rpow_total w (cd_axis w hd) hd
    exact ⟨e,g,e,d,h,first,one,am_one_live w,op_split_one w first,self b e be,
      fun _ bb => within_trans w (self e b (am_rev be)) ⟨b,hb,bb⟩,two,dh,
      within_trans w ⟨e,one,two⟩ (op_pow_covers w hd ⟨e,one,am_one_live w,two⟩ dh)⟩
  obtain ⟨m,g,c,i,h,whole,hc,nc,cover,am,low,mm,dh,ch⟩ := ih na
  have hm := (op_row_counts w whole).1
  rcases op_bound w hb hm with bm|mb
  · obtain ⟨j,aa⟩ := (an_group w).reversible.toProbeSum.total a a
    exact ⟨m,g,c,i,h,whole,hc,nc,cover,bm,
      fun _ bb => within_trans w (low j aa) (op_limit_add w step step aa bb),mm,dh,ch⟩
  obtain ⟨k,hk,_,mk⟩ := id mb
  have ma := (odd_upper w ab (show Within Q e o m b from ⟨k,hk,mk⟩)).resolve_right
    (fun eq => read_no_back w mb (self b m (am_rev eq)))
  obtain ⟨j,hj,je⟩ := (rc_cases hm).resolve_left
    (fun mo => na (am_trans (count_bound_antisymm w am ma) mo))
  have bi := op_limit_add w am (show Within Q e o e m from ⟨j,hj,an_swap w je⟩) ab mm
  obtain ⟨u,ii⟩ := (an_group w).reversible.toProbeSum.total i i
  have hh := op_period_power_count w hd dh
  obtain ⟨s,_,hs⟩ := cd_mul w hh hh
  obtain ⟨z,q,total,hq,nq,new,qs⟩ := op_split_grow w two whole hc nc cover mm dh ch hs
  have le := within_trans w ma step
  exact ⟨i,z,q,u,s,total,hq,nq,new,bi,fun _ bb => op_limit_add w le le mm bb,ii,
    rpow_add w dh dh ii hs,qs⟩

#print axioms OPSplitStage
#print axioms op_split_stage
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
