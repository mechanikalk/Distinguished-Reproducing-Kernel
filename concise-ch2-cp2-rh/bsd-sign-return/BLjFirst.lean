import BLjBasic
import BUlDown

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P G : X → X → Prop}
variable {e o f p a : X}

/-- Read one prime column in exponent order. A first negative entry
    has a predecessor because the entry at exponent zero is the unit. -/
theorem blj_first (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (one : G e e) (hp : CountPrime Q e o p) (ha : rc_count Q e o a) :
    BLjClear Q e o G p a ∨ ∃ k j d x, rc_count Q e o k ∧ IntrinsicSum Q k e j ∧
      Within Q e o j a ∧ rpow_at Q e o p j d ∧ G d x ∧ Smaller Q e o x o ∧
      BLjClear Q e o G p k := by
  refine rc_induct ha (fun b => BLjClear Q e o G p b ∨
    ∃ k j d x, rc_count Q e o k ∧ IntrinsicSum Q k e j ∧ Within Q e o j b ∧
      rpow_at Q e o p j d ∧ G d x ∧ Smaller Q e o x o ∧ BLjClear Q e o G p k) ?_ ?_
  · intro b bo
    refine .inl ?_
    rintro i d x pow ⟨r,hr,ir⟩ dx
    have io := (ro_proper w (roc_nonnegative w (rpow_count pow)) (roc_nonnegative w hr)
      ((ag_rows w am_refl am_refl bo).mp ir)).1
    have de := (rpow_zero_iff w (cd_axis w hp.1) io).mp pow
    exact count_move w (count_one w)
      (data.2.2 e d e x (count_one w) (am_one_live w) (am_rev de) one dx)
  intro k j hk prev kj
  rcases prev with clear|⟨l,i,d,x,hl,li,ik,pow,dx,neg,clear⟩
  · obtain ⟨d,_,pow,_⟩ := rpow_total w (cd_axis w hp.1) (rc_succ hk kj)
    obtain ⟨hd,nd⟩ := tally_input w ((multiplicity_power w hp pow p).1 am_refl)
    obtain ⟨x,dx⟩ := data.1 d hd nd
    rcases bul_sign w (data.2.1 d x hd nd dx) with hx|neg
    · refine .inl ?_
      intro i b y ib ij by'
      rcases hs_row_cases w i j with same|ne
      · exact count_move w hx
          (data.2.2 d b x y hd nd (rpow_congr w pow ib am_refl (am_rev same)) dx by')
      exact clear i b y ib (bqh_back w kj ij ne) by'
    exact .inr ⟨k,j,d,x,hk,kj,bo_inside w,pow,dx,neg,clear⟩
  exact .inr ⟨l,i,d,x,hl,li,within_trans w ik ⟨e,count_one w,kj⟩,pow,dx,neg,clear⟩

#print axioms blj_first
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
