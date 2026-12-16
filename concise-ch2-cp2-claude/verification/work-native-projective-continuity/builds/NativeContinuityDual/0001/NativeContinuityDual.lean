import NativeContinuitySolution

/-! Every admissible sign of the mirror quotient gives the supported
solution. The same criterion holds on the contacts of either reading. -/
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

theorem supported_iff (m : Mobile Q e f i) (cov : Cover Q e) (s : Settled Q e) :
    Generator Q e j ↔ SupportedContinuity Q e f j :=
  ⟨fun g => supported_continuity.mp (generator_basis m cov s g).inputs,
    fun a => (generator_iff m).mpr (Basis.intrinsic_iff.mpr (supported_continuity.mpr a)).turning⟩

theorem Reproducing.solution (k : Reproducing K) :
    ∃ e f b, let Q := TableEdges K
      Planar Q e f ∧ Agree K (Dual Q e b) ∧ Agree K (Recompute K) ∧
      Cover Q e ∧ Filled Q e ∧ Stable Q e ∧
      (∃ j l, Opposite Q e f j l ∧ j≠l ∧ ∀ x, SupportedContinuity Q e f x ↔ x=j ∨ x=l) ∧
      (∀ j, (Generator Q e j ↔ SupportedContinuity Q e f j) ∧
        (Generator Q e j ↔ ∃ S, TableSelected K S ∧ S e j) ∧
        (Generator Q e j → ContinuityReport Q e f j)) ∧
      Produced Q e (ReadQ K) ∧ Produced Q e (ReadS K) ∧
      ∀ A, Produced Q e A → FromReading Q e A ∧ Agree K (Flow.Signed A b) ∧
        (∀ d, Reproducing (Flow.Signed A d)) ∧
        (∀ j, Equator A j ↔ SupportedContinuity (Flow.Contact A) e f j) ∧
        Cover (Flow.Contact A) e ∧ Filled (Flow.Contact A) e ∧ Stable (Flow.Contact A) e := by
  obtain ⟨e,f,b,h,c,cov,s⟩ := k
  obtain ⟨_,m⟩ := Direction.plane_iff.mp (planar_iff.mp h)
  have a := (calibration_iff m b).mp c
  have r := recognize m.panel a
  obtain ⟨q,l⟩ := reads r
  have test (x : X) := supported_iff (j:=x) m cov s
  obtain ⟨j,k,opp,ne,exactly⟩ := generator_pair m cov
  have g := (exactly j).mpr (.inl rfl)
  have initial := (generator_basis m cov s g).inputs
  refine ⟨e,f,b,h,a,r.again,cov,settled_filled m s,settled_stable m s,
    ⟨j,k,opp,ne,fun x => (test x).symm.trans (exactly x)⟩,
    fun x => ⟨test x,generator_action m b c,fun u =>
      continuity_report (generator_basis m cov s u).inputs⟩,.inl q,.inr l,?_⟩
  intro A a'
  have ch := (produced_iff m.panel).mp a'
  have read := m.recover ch
  have eq := read.decoded.decodes.contact
  have rt := continuity_report (transfer_three initial eq)
  have sw := (planar_iff.mpr (m.transfer eq).plane).sweep
  have out := rt.feedback sw
  refine ⟨read,(calibration_channel m ch b).mp c,
    ((continuity_report initial).read h.sweep A a').2,?_,(rt.inputs sw).2.1,out.1,out.2.1⟩
  intro x
  apply ((generator_reading (j:=x) m ch).symm.trans (test x)).trans
  exact ⟨fun u => supported_continuity.mp (transfer_three (supported_continuity.mpr u) eq),
    fun u => supported_continuity.mp (transfer_three (supported_continuity.mpr u)
      (fun v w => (eq v w).symm))⟩

theorem exact_table : Reproducing K ↔
    ∃ e f i b, let Q := TableEdges K
      SupportedContinuity Q e f i ∧ Sweep Q e ∧ Agree K (Dual Q e b) := by
  apply (reproducing_iff.trans Generation.exact_table).trans
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr (supported_generation.symm.trans supported_continuity) Iff.rfl

#print axioms supported_iff
#print axioms Reproducing.solution
#print axioms exact_table
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity
