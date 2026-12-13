import NativeContinuityGraph

/-! The tests on all generated observations imply the basis for every admissible orientation. No chosen phase enters the table criterion. -/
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

def Reproducing (K : X → X → X → Prop) :=
  ∃ e f b, let Q := TableEdges K
    Planar Q e f ∧ Calibration Q e K b ∧ Cover Q e ∧ Settled Q e

omit m in
theorem reproducing_iff : Reproducing K ↔ Verified K := by
  constructor
  · rintro ⟨e,f,b,h,c,r⟩
    obtain ⟨_,v⟩ := Direction.plane_iff.mp (planar_iff.mp h)
    obtain ⟨j,t,cov,l⟩ := (range_iff v).mp r
    have u := recognize v.panel ((calibration_iff v b).mp c)
    have ch := (produced_iff v.panel).mp (.inl (reads u).1)
    exact ⟨e,f,b,j,h,c,(equator_iff v ch).mpr t,cov,l⟩
  · rintro ⟨e,f,b,j,h,c,test,cov,l⟩
    obtain ⟨_,v⟩ := Direction.plane_iff.mp (planar_iff.mp h)
    have u := recognize v.panel ((calibration_iff v b).mp c)
    have ch := (produced_iff v.panel).mp (.inl (reads u).1)
    exact ⟨e,f,b,h,c,(range_iff v).mpr ⟨j,(equator_iff v ch).mp test,cov,l⟩⟩

theorem generator_basis (cov : Cover Q e) (settled : Settled Q e) (gen : Generator Q e j) :
    Basis.Intrinsic Q e f j := by
  have t := (generator_iff m).mp gen
  have act := Direction.selected_phase t m.bootstrap.clean
  exact ⟨geometric_iff.mpr t.panel,⟨_,bridge_of_pair m.panel act.1.1,selected_unit t⟩,
    (cover_iff m t).mp cov,(settled_iff (on_turn m t) t).mp settled⟩

theorem generator_reading (ch : Flow.Channel Q e A) :
    Generator Q e j ↔ Equator A j :=
  (generator_iff m).trans (equator_iff m ch).symm

theorem generator_pair (cov : Cover Q e) :
    ∃ j k, Opposite Q e f j k ∧ j≠k ∧ ∀ x, Generator Q e x ↔ x=j ∨ x=k := by
  obtain ⟨j,g⟩ := cover_generator m cov
  have ch := Basis.quad Q e
  obtain ⟨k,opp,ne,all⟩ := candidates m ch ((generator_reading m ch).mp g)
  exact ⟨j,k,opp,ne,fun x => (generator_reading m ch).trans (all _ ch x)⟩

theorem generator_action (b : Bool) (c : Calibration Q e K b) :
    Generator Q e j ↔ ∃ S, TableSelected K S ∧ S e j :=
  (generator_iff m).trans (Direction.turn_iff m.plane b ((calibration_iff m b).mp c))

theorem basis_all : Cover Q e ∧ Settled Q e ↔
    (∃ j, Generator Q e j) ∧ ∀ j, Generator Q e j → Basis.Intrinsic Q e f j := by
  refine ⟨fun ⟨cov,s⟩ => ⟨cover_generator m cov,fun _ => generator_basis m cov s⟩,?_⟩
  rintro ⟨⟨j,t⟩,all⟩
  have b := all j t
  exact (range_iff m).mpr ⟨j,(generator_iff m).mp t,b.cover,b.limits⟩

#print axioms reproducing_iff
#print axioms generator_basis
#print axioms generator_reading
#print axioms generator_pair
#print axioms generator_action
#print axioms basis_all
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity
