import NativeDirectionSolution

/-! Attach the symmetry and measurement results to accepted solution
levels. The direct geometric construction is independent of this comparison. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction
open Seed
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l m : X}

open Projective (quadrance spread metric)
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

theorem Returns.solution (k : Returns K) :
    ∃ e f i S b, let Q := TableEdges K
      SupportedDirection Q e f i ∧ DirectionReport Q e f i ∧ Geometry Q e f ∧
      Agree K (Recompute K) ∧ (Pole K ↔ b=false) ∧ Agree K (Dual Q e b) ∧
      TableSelected K S ∧ S e i ∧ PresentsPhase Q e f i S ∧
      TableSelected K (Reverse S) ∧ (¬ ∀ x y, S x y ↔ S y x) ∧
      (∀ T, TableSelected K T ↔ (∀ x y, S x y ↔ T x y) ∨ (∀ x y, S x y ↔ T y x)) ∧
      ∀ A, Flow.Channel Q e A → FromReading Q e A ∧ Agree K (Flow.Signed A b) ∧
        (∀ d, Returns (Flow.Signed A d) ∧ TableSelected (Flow.Signed A d) S) ∧
        SupportedDirection (Flow.Contact A) e f i := by
  obtain ⟨e,f,i,S,b,c,m,sel,first,phase,r,t,a⟩ := k.output
  obtain ⟨rev,ne,all⟩ := k.1.two sel
  have h := c.inputs
  have clean := m.bootstrap.clean
  have act := (selected_iff m.panel clean b a).mp sel
  have report := direction_report h
  have motion := report.sweep.mpr (mobile_iff.mp m).2
  refine ⟨e,f,i,S,b,supported_direction.mp h,report,m.plane.recover,r.again,t,a,
    sel,first,phase,rev,ne,all,?_⟩
  intro A ch
  obtain ⟨q,out,_⟩ := report.read motion A ch
  have d := q.decoded
  exact ⟨q,fun x y z => (a x y z).trans (d.arithmetic.signed b x y z).symm,
    fun l => ⟨out l,(selected_iff m.panel clean l (d.arithmetic.signed l)).mpr act⟩,
    supported_direction.mp (transfer_three h d.decodes.contact)⟩

theorem exact_table : Returns K ↔
    ∃ e f i b, let Q := TableEdges K
      SupportedDirection Q e f i ∧ Sweep Q e ∧ Agree K (Dual Q e b) := by
  constructor
  · intro k
    obtain ⟨e,f,i,_,b,s,r,g,_,_,a,_⟩ := k.solution
    exact ⟨e,f,i,b,s,r.geometry.mpr g,a⟩
  · rintro ⟨e,f,i,b,s,move,a⟩
    exact ((direction_report (supported_direction.mpr s)).kernel b K a).2.2 move |>.1

#print axioms Returns.solution
#print axioms exact_table
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction
