import NativeAreaBootstrap

/-! Construct the arithmetic on each measurement and return to a proposed table. The conditions on the geometric carrier and on the labels remain separate. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable (p : ReciprocalPanel Q e f i)
include p

def RealizedTable (K : X → X → X → Prop) :=
  ∃ e f b, let Q := TableEdges K
    Planar Q e f ∧ Survey Q e f K b ∧ Cover Q e ∧ Settled Q e

omit p in
theorem realized_table : RealizedTable K ↔ Reproducing K := by
  constructor
  · rintro ⟨e,f,b,h,test,rest⟩
    obtain ⟨_,m⟩ := Direction.plane_iff.mp (planar_iff.mp h)
    exact ⟨e,f,b,h,(survey_calibration m b).mp test,rest⟩
  · rintro ⟨e,f,b,h,c,rest⟩
    obtain ⟨_,m⟩ := Direction.plane_iff.mp (planar_iff.mp h)
    exact ⟨e,f,b,h,(survey_calibration m b).mpr c,rest⟩

omit p in
theorem RealizedTable.output (k : RealizedTable K) :
    ∃ e f b, let Q := TableEdges K
      Planar Q e f ∧ Survey Q e f K b ∧ AreaReplay Q e b K ∧
      Agree K (SignedRatio Q e f b) ∧ Agree K (Recompute K) ∧
      Builds Q e f (AreaQuadrance Q e f true) ∧ Builds Q e f (AreaSpread Q e f true) ∧
      Builds Q e f (ReadQ K) ∧ Builds Q e f (ReadS K) ∧
      (∀ S, TableAction K S ↔ PairAction Q e f S) ∧
      Cover Q e ∧ Settled Q e ∧
      ∀ j, Generator Q e j → Basis.Intrinsic Q e f j := by
  obtain ⟨e,f,b,h,test,cov,s⟩ := k
  obtain ⟨_,m⟩ := Direction.plane_iff.mp (planar_iff.mp h)
  have replay := survey_replay m test
  have val := (survey_iff m.panel (m.bootstrap.clean e) b).mp test
  obtain ⟨q,t,_⟩ := bootstrap_areas h
  exact ⟨e,f,b,h,test,replay,fun x y z => (val x y z).trans
    (signed_ratio m.panel (m.bootstrap.clean e) b x y z).symm,
    (recognize m.panel val).again,q,t,builds m (.inl replay.quadrance),builds m (.inr replay.spread),
    fun _ => action_iff m.panel m.bootstrap.clean b val,cov,s,fun _ => generator_basis m cov s⟩

omit p in
theorem symmetry_limit (k : RealizedTable K) :
    Equivalent (TableEdges K) (TableEdges (Transposed K)) ∧
    (∀ T, TableAction K T ↔ TableAction (Transposed K) T) ∧
    (∀ T, TableSelected K T ↔ TableSelected (Transposed K) T) ∧
    Agree (Recompute (Transposed K)) K ∧
    (∃ x y z, Transposed K x y z ∧ ¬ K x y z) ∧ ¬ State (Transposed K) := by
  have v := reproducing_iff.mp (realized_table.mp k)
  have raw := state_iff.mp v.state
  obtain ⟨e,f,b,j,h,c,test,_⟩ := v
  obtain ⟨_,m⟩ := Direction.plane_iff.mp (planar_iff.mp h)
  have val := (calibration_iff m b).mp c
  have ch := (produced_iff m.panel).mp (.inl (reads (recognize m.panel val)).1)
  obtain ⟨_,sel,_⟩ := (equator_selection m ch b val).mp test
  obtain ⟨_,_,edges,actions,selected,replay,diff,_,no⟩ := transpose_counterexample raw sel
  exact ⟨edges,actions,selected,replay,diff,fun t => no (state_iff.mp t)⟩

#print axioms RealizedTable

#print axioms realized_table
#print axioms RealizedTable.output
#print axioms symmetry_limit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw
