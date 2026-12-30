import BFsReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P F : X → X → Prop}
variable {e o f p n x y : X}

/-- A scan with just one possible contribution is zero up to that
    position and carries the same reading at every later step. -/
theorem bqr_single (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o) (pn : Within Q e o p n) (read : F p x)
    (zero : ∀ a u, rc_count Q e o a → ¬ SameRow Q a o → Within Q e o a n →
      ¬ SameRow Q a p → F a u → SameRow Q u o)
    (scan : BOScan Q e o F o n y) : SameRow Q x y := by
  refine (scan (fun i s => Within Q e o i n →
    (Within Q e o p i → SameRow Q x s) ∧ (¬ Within Q e o p i → SameRow Q s o))
    ?_ ?_ (bo_inside w)).1 pn
  · intro i s io so _
    refine ⟨?_,fun _ => so⟩
    rintro ⟨d,hd,pd⟩
    exact (np (ro_proper w (roc_nonnegative w hp) (roc_nonnegative w hd)
      ((ag_rows w am_refl am_refl io).mp pd)).1).elim
  intro i j s v hi ih ij step jn
  have hj := rc_succ hi ij
  have nj := roc_live w hi ij
  have le : Within Q e o i j := ⟨e,count_one w,ij⟩
  obtain ⟨seen,prior⟩ := ih (within_trans w le jn)
  obtain ⟨_,u,ju,su⟩ := step.resolve_right (fun no => no.1 (cd_zero w hj am_refl))
  rcases hs_row_cases w j p with jp|ne
  · have so := prior (read_no_back w ⟨e,count_one w,am_one_live w,
      (ag_rows w am_refl am_refl jp).mp ij⟩)
    have xu := data.2.2 p j x u hp np (am_rev jp) read ju
    exact ⟨fun _ => am_trans xu ((rc_add_zero w so).mp (an_swap w su)),
      fun no => (no ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev jp)⟩).elim⟩
  have sv := (rc_add_zero w (zero j u hj nj jn ne ju)).mp su
  exact ⟨fun pj => am_trans (seen (bqh_back w ij pj (fun eq => ne (am_rev eq)))) sv,
    fun no => am_trans (am_rev sv) (prior (fun pi => no (within_trans w pi le)))⟩

#print axioms bqr_single
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
