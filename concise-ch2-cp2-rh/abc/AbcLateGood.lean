import AbcLateClass
import AbcLateFinite
import AbcLateJoin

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
variable {A B C E F H I J K L R S T U V W Y Z : X}

/-- The same B survives at every degree, with all of its primes
    in the chosen residue class. -/
def AbcLateGood (Q : X → X → Prop) (e o d h V Y B : X) : Prop :=
  AbcLateClass Q e o V B ∧ AbcLayerSequence Q e o d h Y B

theorem abc_late_unit (w : rw_marked Q e o f M D P) (d h V Y : X) :
    AbcLateGood Q e o d h V Y e := by
  constructor
  · rintro p hp ⟨a,ha,pa⟩
    exact (hp.2.2.1 (factor_one w hp.1 ha pa).1).elim
  intro t r T i j l H W A _ _ _ _ _ _ _ _ eA p n s v u b c hp hn ns _ _ ps _ ba
  have unit : rpow_at Q e o e r e :=
    (rpow_count eA) (fun i => rpow_at Q e o e i e)
      (fun _ io => rpow_null am_unit io am_refl)
      (fun _ _ prev step => rpow_succ prev step am_one_left)
  obtain ⟨q,hq,pq⟩ := cd_trans w (abc_fold_divides w hp.1 (roc_live w hn ns) ps) ba
  exact (hp.2.2.1 (factor_one w hp.1 hq
    (am_move w pq am_refl am_refl (rpow_unique w eA unit))).1).elim

theorem abc_late_down (w : rw_marked Q e o f M D P)
    (hB : rc_count Q e o B) (ab : CountDvd Q e o a B)
    (good : AbcLateGood Q e o d h V Y B) : AbcLateGood Q e o d h V Y a := by
  refine ⟨fun p hp pa => good.1 p hp (cd_trans w pa ab),?_⟩
  intro t r T i j l H W A dr rr hi hj jl Ti Hl YW aA
  obtain ⟨Z,_,BZ,_⟩ := rpow_total w (cd_axis w hB) (rpow_count aA)
  have read := good.2 t r T i j l H W Z dr rr hi hj jl Ti Hl YW BZ
  intro p n s v u b c hp hn ns nn vu ps pu ba
  exact read p n s v u b c hp hn ns nn vu ps pu (cd_trans w ba (abc_dvd_power w ab aA BZ))

/-- A positive product passes if every one of its prime powers
    passes at the same parameters. -/
theorem abc_late_combine (w : rw_marked Q e o f M D P)
    (hY : rc_count Q e o Y) (hB : rc_count Q e o B) (nB : ¬ SameRow Q B o)
    (all : ∀ p s a, CountPrime Q e o p → rpow_at Q e o p s a →
      CountDvd Q e o a B → AbcLateGood Q e o d h V Y a) :
    AbcLateGood Q e o d h V Y B := by
  refine ⟨fun p hp pb =>
    (all p e p hp (rpow_one w (cd_axis w hp.1)) pb).1 p hp (cd_self w hp.1),?_⟩
  intro t r T i j l H W A dr rr hi hj jl Ti Hl YW BA
  have hW := abc_power_count w hY YW
  obtain ⟨x,first⟩ := abc_first_exists w hj hW
  apply (abc_layer_read w hj hW first (abc_power_count w hB BA) (abc_power_live w hB nB BA)).mp
  apply abc_late_product w hB nB first.1 first.2.1 BA
  intro p s a u hp pa ab au
  have ha := abc_power_count w hp.1 pa
  have na := abc_power_live w hp.1 hp.2.1 pa
  exact (abc_layer_read w hj hW first (abc_power_count w ha au) (abc_power_live w ha na au)).mpr
    ((all p s a hp pa ab).2 t r T i j l H W u dr rr hi hj jl Ti Hl YW au)

#print axioms AbcLateGood
#print axioms abc_late_unit
#print axioms abc_late_down
#print axioms abc_late_combine
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
