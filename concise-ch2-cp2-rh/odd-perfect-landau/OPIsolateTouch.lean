import OPIsolateChoose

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


/-- L bounds the input whenever the excess lies in the specified
    interval. The same L also sets the width of the interval. -/
def OPIsolate (Q : X → X → Prop) (e o d l k B L : X) : Prop :=
  rc_count Q e o L ∧ (¬ SameRow Q L o) ∧ ∀ n c s, DivisorRead Q e o n c s →
    (¬ CountDvd Q e o d n) → OPFew Q e o n k → OPIsolateAt Q e o d l B L n s →
    Within Q e o n L

theorem op_isolate_unit {L : X} (w : rw_marked Q e o f M D P)
    (hL : rc_count Q e o L) (nL : ¬ SameRow Q L o)
    (ne : SameRow Q n e) : Within Q e o n L := by
  obtain ⟨j,hj,je⟩ := (rc_cases hL).resolve_left nL
  exact ⟨j,hj,an_swap w ((ag_rows w am_refl ne am_refl).mpr je)⟩

/-- In the absence of prime rows the endpoint is the unit. -/
theorem op_isolate_start {B : X} (w : rw_marked Q e o f M D P)
    (ko : SameRow Q k o) : OPIsolate Q e o d l k B e := by
  refine ⟨count_one w,am_one_live w,?_⟩
  intro n c s read _ few _
  have hn := (count_read_counts w read.2).1
  rcases hs_row_cases w n e with ne|ne
  · exact op_isolate_unit w (count_one w) (am_one_live w) ne
  obtain ⟨p,hp,pn⟩ := count_prime_factor w hn read.1 ne
  obtain ⟨j,je,rest⟩ := op_tail_remove w few hp pn
    (show CountDvd Q e o e n from ⟨n,hn,am_one_left⟩)
    (fun ⟨y,hy,py⟩ => hp.2.2.1 (factor_one w hp.1 hy py).1)
  exact (roc_live w rest.1 je ko).elim

/-- Transfer a strict inequality by bounding the scaled left side. -/
theorem op_isolate_pull (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hm : rc_count Q e o m) (hx : rc_count Q e o x)
    (am : am_mul Q e o a m n) (ax : am_mul Q e o a x r)
    (ry : Within Q e o r y) (yn : Smaller Q e o y n) : Smaller Q e o x m := by
  exact (op_bound w hm hx).resolve_left fun mx =>
    read_no_back w yn (within_trans w (op_within_mul w ha mx am ax) ry)

#print axioms OPIsolate
#print axioms op_isolate_unit
#print axioms op_isolate_start
#print axioms op_isolate_pull
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
