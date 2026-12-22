import OPCellLevel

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

variable {G : X → X → Prop} {L W : X}

/-- The positive gap from one to the prime makes the power
    advance at least one row at every step. -/
theorem op_cell_succ (w : rw_marked Q e o f M D P)
    (hr : CountPrime Q e o r) (pow : rpow_at Q e o r i b)
    (ie : IntrinsicSum Q i e c) : Within Q e o c b := by
  obtain ⟨a,ha,ae⟩ := (rc_cases hr.1).resolve_left hr.2.1
  have big : Smaller Q e o e r :=
    ⟨a,ha,fun ao => hr.2.2.1 (am_rev ((rc_add_zero w ao).mp (an_swap w ae))),an_swap w ae⟩
  refine rpow_induct pow (fun i b => ∀ c, IntrinsicSum Q i e c → Within Q e o c b)
    ?_ ?_ c ie
  · intro i b io be c ic
    have ec := (rc_add_zero w io).mp (an_swap w ic)
    exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_trans (am_rev ec) (am_rev be))⟩
  intro j k y z jy prev jk ry c kc
  obtain ⟨v,hv,nv,kv⟩ := op_limit_strict w (rc_succ (rpow_count jy) jk)
    (count_mul w hr.1 (op_period_power_count w hr.1 jy) ry)
    (prev k jk) (op_pow_advance w hr.1 big jy ry)
  obtain ⟨s,hs,se⟩ := (rc_cases hv).resolve_left nv
  exact ⟨s,hs,bezout_translate w (an_swap w se) kc kv⟩

/-- Twice each dividing prime power suffices for its level. -/
theorem op_cell_collect (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (run : OPGridRun Q e o (OPGridDist Q e o m) L G W)
    (hW : rc_count Q e o W) (nW : ¬ SameRow Q W o)
    (hx : rc_count Q e o x) (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e n)
    (odd : ¬ CountDvd Q e o d n) (hq : rc_count Q e o q) (qn : CountDvd Q e o q n)
    (all : ∀ r i b u, CountPrime Q e o r → (¬ SameRow Q i o) → rpow_at Q e o r i b →
      CountDvd Q e o b q → IntrinsicSum Q b b u → Within Q e o u L)
    (dl : am_mul Q e o d L z) (pow : rpow_at Q e o q z y) : CountDvd Q e o y W := by
  refine op_cell_collect_level w two hm nm run hW nW hx xx ae odd hq qn ?_ dl pow
  intro r i c u hr ni ti ie rc
  obtain ⟨b,rb,bq⟩ := (multiplicity_greatest w hr ti).1
  obtain ⟨j,hj,ji⟩ := (rc_cases (rpow_count rb)).resolve_left ni
  obtain ⟨v,_,rj,_⟩ := rpow_total w (cd_axis w hr.1) hj
  have rv := (rpow_step w rj ji).mp rb
  have iv := op_cell_succ w hr rj ji
  have ev := within_trans w (show Within Q e o e i from ⟨j,hj,an_swap w ji⟩) iv
  obtain ⟨g,vv⟩ := (an_group w).reversible.toProbeSum.total v v
  obtain ⟨s,_,rg⟩ := cd_mul w hr.1 (count_add w (op_period_power_count w hr.1 rj)
    (op_period_power_count w hr.1 rj) vv)
  exact within_trans w (op_within_mul w hr.1 (op_limit_add w iv ev ie vv) rc rg)
    (all r i b s hr ni rb bq (ag_distrib w vv rv rv rg))

#print axioms op_cell_succ
#print axioms op_cell_collect
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
