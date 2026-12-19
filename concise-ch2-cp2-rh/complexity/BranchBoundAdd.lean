import BranchFactorization

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q M D P R S T : X → X → Prop}
variable {K L : X → X → X → Prop} {e o f a b c d n t u v x y z : X}

variable {A B U V W : X → X → Prop} {i j k m : X}
variable {F G H : (X → X → Prop) → Prop} {l p q h : X}
variable {Y Z C E : X → X → Prop}

/-- The gaps from two counts to a common bound add to the gap
    from their sum to the doubled bound. -/
theorem branch_bound_add (w : rw_marked Q e o f M D P) :
    let within := fun d i => rc_count Q e o i ∧ ¬ ro_less Q e o d i
    ∀ d m i j k, rc_count Q e o d → IntrinsicSum Q d d m →
      within d i → within d j → IntrinsicSum Q i j k → within m k := by
  intro within d m i j k hd dd hi hj ij
  have gap (x : X) (h : within d x) : ∃ a, rc_count Q e o a ∧ IntrinsicSum Q x a d := by
    obtain ⟨a,ha,xa|da⟩ := rc_distance w h.1 hd
    · exact ⟨a,ha,xa⟩
    rcases rc_cases ha with z|⟨p,hp,pa⟩
    · exact ⟨a,ha,(rc_add_zero w z).mpr (am_rev ((rc_add_zero w z).mp da))⟩
    exact (h.2 ((roc_gap w hd h.1).mpr ⟨a,ha,roc_live w hp pa,da⟩)).elim
  obtain ⟨a,ha,ia⟩ := gap i hi
  obtain ⟨b,hb,jb⟩ := gap j hj
  obtain ⟨c,ab⟩ := (an_group w).reversible.toProbeSum.total a b
  have hk := branch_add w hi.1 hj.1 ij
  exact ⟨hk,branch_lower w hk (branch_add w ha hb ab) (raq_medial w ia jb ij ab dd)⟩

#print axioms branch_bound_add
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
