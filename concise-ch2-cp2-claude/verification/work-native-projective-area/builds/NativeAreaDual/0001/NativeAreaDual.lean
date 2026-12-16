import NativeAreaSolution

/-! Compare the operational test, generation from a separate incidence relation and the supported construction on the table's own edges. -/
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

omit p in
theorem generate (d : Planar Q e f) (cov : Cover Q e) (s : Settled Q e) :
    ∀ b, RealizedTable (SignedRatio Q e f b) ∧
      ∀ A, Flow.Channel Q e A → RealizedTable (FromMetric A b) := by
  obtain ⟨_,m⟩ := Direction.plane_iff.mp (planar_iff.mp d)
  obtain ⟨_,g⟩ := cover_generator m cov
  exact (area_report (generator_basis m cov s g).inputs).construction d.sweep

omit p in
theorem generated_by_area : RealizedTable K ↔
    ∃ Q e f b, Planar Q e f ∧ Cover Q e ∧ Settled Q e ∧ Agree K (SignedRatio Q e f b) := by
  constructor
  · intro k
    obtain ⟨e,f,b,d,_,_,a,_,_,_,_,_,_,cov,s,_⟩ := k.output
    exact ⟨_,e,f,b,d,cov,s,a⟩
  · rintro ⟨Q,e,f,b,d,cov,s,a⟩
    obtain ⟨_,m⟩ := Direction.plane_iff.mp (planar_iff.mp d)
    obtain ⟨_,g⟩ := cover_generator m cov
    have r := area_report (generator_basis m cov s g).inputs
    have c := m.bootstrap.clean e
    exact (r.replay d.sweep K b ((r.observations c K b).mpr
      (fun x y z => (a x y z).trans (r.ratio c b x y z)))).2.1

omit p in
theorem exact_table : RealizedTable K ↔
    ∃ e f i b, let Q := TableEdges K
      SupportedArea Q e f i ∧ Sweep Q e ∧ Agree K (Dual Q e b) := by
  apply (realized_table.trans Continuity.exact_table).trans
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr (supported_continuity.symm.trans supported_area) Iff.rfl

omit p in
theorem RealizedTable.solution (k : RealizedTable K) :
    ∃ e f b, let Q := TableEdges K
      Planar Q e f ∧ AreaReplay Q e b K ∧ Agree K (Recompute K) ∧
      Builds Q e f (ReadQ K) ∧ Builds Q e f (ReadS K) ∧
      (∀ S, TableAction K S ↔ PairAction Q e f S) ∧
      (∃ j l, Opposite Q e f j l ∧ j≠l ∧ ∀ x, SupportedArea Q e f x ↔ x=j ∨ x=l) ∧
      (∀ j, Generator Q e j ↔ SupportedArea Q e f j) ∧
      (∀ j, Generator Q e j → AreaReport Q e f j) ∧
      ¬ State (Transposed K) := by
  have no := (symmetry_limit k).2.2.2.2.2
  obtain ⟨e,f,b,d,_,replay,_,a,_,_,q,t,act,cov,s,back⟩ := k.output
  obtain ⟨_,m⟩ := Direction.plane_iff.mp (planar_iff.mp d)
  have test (x) : Generator (TableEdges K) e x ↔ SupportedArea (TableEdges K) e f x :=
    (Continuity.supported_iff m cov s).trans (supported_continuity.symm.trans supported_area)
  obtain ⟨j,l,opp,ne,all⟩ := generator_pair m cov
  exact ⟨e,f,b,d,replay,a,q,t,act,⟨j,l,opp,ne,fun x => (test x).symm.trans (all x)⟩,test,
    fun x g => area_report (back x g).inputs,no⟩

#print axioms generate
#print axioms generated_by_area
#print axioms exact_table
#print axioms RealizedTable.solution
end Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw
