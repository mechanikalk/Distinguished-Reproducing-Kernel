import AbcReturnJoin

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

/-- Keep a given return as a divisor while realizing every possible
    test through h. A failed test excludes every input at once. -/
theorem abc_return_extend (w : rw_marked Q e o f M D P)
    (hh : rc_count Q e o h) (start : AbcFullReturn Q e o m) :
    ∃ n, AbcFullReturn Q e o n ∧ CountDvd Q e o m n ∧
      ∀ d, rc_count Q e o d → (¬ SameRow Q d o) → Within Q e o d h →
        (CountDvd Q e o d n ↔ TurnRoot Q e o d) := by
  have hm := (abc_return_positive w start).1
  let Good := fun a => ∃ n, AbcFullReturn Q e o n ∧ CountDvd Q e o m n ∧
    ∀ d, rc_count Q e o d → (¬ SameRow Q d o) → Within Q e o d a →
      TurnRoot Q e o d → CountDvd Q e o d n
  have run : Good h := by
    refine rc_induct hh Good ?_ ?_
    · intro a ao
      refine ⟨m,start,cd_self w hm,?_⟩
      rintro d hd nd ⟨j,hj,dj⟩ _
      exact (nd (ro_proper w (roc_nonnegative w hd) (roc_nonnegative w hj)
        ((ag_rows w am_refl am_refl ao).mp dj)).1).elim
    rintro a b ha ⟨n,old,mn,all⟩ ab
    have hb := rc_succ ha ab
    have nb := roc_live w ha ab
    obtain ⟨hn,nn⟩ := abc_return_positive w old
    have step : ∃ t, AbcFullReturn Q e o t ∧ CountDvd Q e o n t ∧
        (TurnRoot Q e o b → CountDvd Q e o b t) := by
      rcases abc_return_decide w hb nb with yes|no
      · have root := (abc_return_root w).mpr ⟨n,old,cd_self w hn⟩
        obtain ⟨t,ret,nt,bt⟩ := abc_return_join w hn hb nn nb root yes
        exact ⟨t,ret,nt,fun _ => bt⟩
      exact ⟨n,old,cd_self w hn,fun yes => (no yes).elim⟩
    obtain ⟨t,ret,nt,bt⟩ := step
    refine ⟨t,ret,cd_trans w mn nt,?_⟩
    intro d hd nd db hit
    rcases abc_order w hb hd with bd|lt
    · have eq := count_bound_antisymm w db bd
      obtain ⟨x,u,v,hx,xx,uv,dv⟩ := hit
      exact cd_move w (bt ⟨x,u,v,hx,xx,uv,cd_move w dv eq am_refl⟩) (am_rev eq) am_refl
    exact cd_trans w (all d hd nd (abc_radix_previous w ab lt) hit) nt
  obtain ⟨n,ret,mn,all⟩ := run
  exact ⟨n,ret,mn,fun d hd nd dh =>
    ⟨fun dn => (abc_return_root w).mpr ⟨n,ret,dn⟩,all d hd nd dh⟩⟩

/-- One full output suffices for the entire prefix, without first
    selecting an index or an additive decomposition. -/
theorem abc_return_prefix (w : rw_marked Q e o f M D P) (hh : rc_count Q e o h) :
    ∃ n, AbcFullReturn Q e o n ∧
      ∀ d, rc_count Q e o d → (¬ SameRow Q d o) → Within Q e o d h →
        (CountDvd Q e o d n ↔ TurnRoot Q e o d) := by
  obtain ⟨m,em⟩ := (an_group w).reversible.toProbeSum.total e e
  have start : AbcFullReturn Q e o m :=
    (abc_return_read w).mpr ⟨e,e,count_one w,am_one_left,em⟩
  obtain ⟨n,ret,_,all⟩ := abc_return_extend w hh start
  exact ⟨n,ret,all⟩

#print axioms abc_return_extend
#print axioms abc_return_prefix
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
