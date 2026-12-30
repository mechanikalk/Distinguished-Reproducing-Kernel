import BSpBelow
import BSpRough

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop} {F : X → X → Prop}
variable {e o f t : X}

/-- The first term is the full clearing factor. A prefix below that
    factor must contain a negative entry that survived the cut. -/
theorem bsp_entry (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (one : F e e) (ht : rc_count Q e o t)
    (nt : ¬ SameRow Q t o) (low : BSpLow Q e o (BSpRough Q e o t F) e) :
    ∃ n x, rc_count Q e o n ∧ ¬ SameRow Q n o ∧ BSpAvoid Q e o t n ∧
      F n x ∧ Smaller Q e o x o := by
  obtain ⟨d,l,s,b,_,nd,_,_,_,scan,es,bl⟩ := low
  have rough := bsp_rough_data w data ht nt
  have unit := bsp_rough_one w ht nt one
  let Hit := ∃ n x, rc_count Q e o n ∧ ¬ SameRow Q n o ∧ BSpAvoid Q e o t n ∧
    F n x ∧ Smaller Q e o x o
  have result : Hit ∨ (SameRow Q d o ∧ SameRow Q s o) ∨ Within Q e o l s := by
    refine scan (fun i u => Hit ∨ (SameRow Q i o ∧ SameRow Q u o) ∨ Within Q e o l u)
      (fun _ _ io uo => .inr (.inl ⟨io,uo⟩)) ?_
    intro i j u v hi old ij step
    have hj := rc_succ hi ij
    have nj := roc_live w hi ij
    obtain ⟨_,z,⟨q,x,hq,jq,jx,qx⟩,uz⟩ := step.resolve_right
      (fun miss => miss.1 (cd_zero w hj am_refl))
    rcases old with done'|⟨io,uo⟩|lu
    · exact .inl done'
    · have ej := (rc_add_zero w io).mp (an_swap w ij)
      have ex := rough.2.2 e j e x (count_one w) (am_one_live w) ej unit jx
      have ql := am_congr w am_one_left jq ej am_refl
      have zq := am_congr w qx (am_one_right w (cd_axis w hq)) am_refl (am_rev ex)
      have zv := (rc_add_zero w uo).mp (an_swap w uz)
      exact .inr (.inr ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr
        (am_trans (am_rev (am_trans zq ql)) zv)⟩)
    have ho : rc_count Q e o o := rc_null am_refl
    rcases bsp_compare w ho (rough.2.1 j x hj nj jx) with ⟨a,ha,oa⟩|neg
    · have hz := count_mul w hq (count_add w ho ha oa) qx
      exact .inr (.inr (within_trans w lu ⟨z,hz,uz⟩))
    obtain ⟨keep,fx⟩ := jx.resolve_left (fun bad => read_no_back w neg
      ⟨o,ho,(rc_add_zero w am_refl).mpr (am_rev bad.2)⟩)
    exact .inl ⟨j,x,hj,nj,keep,fx,neg⟩
  have sb := am_congr w am_one_left es am_refl am_refl
  exact result.resolve_right (fun rest => read_no_back w bl
    (within_trans w (rest.resolve_left (fun start => nd start.1))
      ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr sb⟩))

#print axioms bsp_entry
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
