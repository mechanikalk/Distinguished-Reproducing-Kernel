import NativeContinuityStable

/-! Existence of intersections and retention of a single fixed contact replace the full row condition. Cover supplies a generator. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity
open Seed Direction Generation
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable (m : Mobile Q e f i)
include m

def Filled (Q : X → X → Prop) (e : X) :=
  ∀ U, Source Q e U → ∃ x, Intersects Q e U x

theorem settled_filled (s : Settled Q e) : Filled Q e :=
  fun _ src => (settled_point m s src).imp fun _ b => b.1

theorem filled_settled (full : Filled Q e) (rel : PreservesTwo Q e Q) : Settled Q e := by
  intro U src a _
  obtain ⟨j,gj,_⟩ := src.1
  obtain ⟨_,gk,hit⟩ := probe_pair m gj
  have sep := separated_of_contact m gj gk hit (preserves_probe m rel gj gk hit)
  have t := (generator_iff m).mp gj
  have one := unique_end (on_turn m t) sep
  obtain ⟨x,h⟩ := full U src
  refine ⟨x,h,fun y r => ?_⟩
  obtain rfl := one U x y ((run_intersection m t).mp ⟨src,h⟩) ((run_intersection m t).mp ⟨src,r⟩)
  exact Iff.rfl

theorem feedback_iff : Settled Q e ↔ Filled Q e ∧ PreservesTwo Q e Q :=
  ⟨fun s => ⟨settled_filled m s,(settled_stable m s).incidence⟩,
    fun ⟨h,r⟩ => filled_settled m h r⟩

theorem fixed_iff (gj : Generator Q e j) (gk : Generator Q e k) (hit : Q j k) :
    Settled Q e ↔ Filled Q e ∧ Retains Q e j k :=
  (feedback_iff m).trans (and_congr Iff.rfl ((probe_iff m gj gk hit).trans (stable_iff m)).symm)

theorem feedback_basis : Cover Q e ∧ Filled Q e ∧ PreservesTwo Q e Q ↔
    (∃ j, Generator Q e j) ∧ ∀ j, Generator Q e j → Basis.Intrinsic Q e f j :=
  (and_congr Iff.rfl (feedback_iff m).symm).trans (basis_all m)

#print axioms settled_filled
#print axioms filled_settled
#print axioms feedback_iff
#print axioms fixed_iff
#print axioms feedback_basis
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity
