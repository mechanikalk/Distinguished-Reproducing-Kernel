import NativeFrameAxis
import NativeFramePencils
import NativeFrameMoves
import NativeFrameTilt

/-! At a new auxiliary mark all the pencil and limit tests transfer.
What remains for the full recovery book is an actual permutation of
the point representatives. Its behavior is tested at just three sites. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l m : X}

def Reverser (Q : X → X → Prop) (e g i : X) :=
  ∃ p : Relabel Q Q, p.send e=e ∧ p.send g=g ∧ p.send i≠i

theorem has_reverser (h : Three Q e f i) : Reverser Q e f i := by
  obtain ⟨p,he,hf,opp,_⟩ := h.ground.2.reflection
  exact ⟨p,he,hf,(h.opposite_distinct opp).symm⟩

variable (h : Three Q e f i)
include h

theorem auxiliary_moves (a : Auxiliary Q e g) :
    PencilMoves Q e g ∧ Projection Q e g ∧ PointTests Q e g i := by
  obtain ⟨_,_,_,unit⟩ := auxiliary_unit h a
  exact ⟨⟨auxiliary_pencils h a,unit.transversal h,unit.rise h,unit.shear h⟩,
    unit.projection h,((unit.arithmetic h).tests i).mp h.point.limits⟩

theorem auxiliary_reflection (a : Auxiliary Q e g) (rev : Reverser Q e g i) :
    Reflection Q e g i := by
  obtain ⟨p,he,hg,ne⟩ := rev
  have ar := auxiliary_arithmetic h a
  refine ⟨p,he,hg,(ar.opposite _ _).mp ((moved_roots h he).2.resolve_left ne),?_⟩
  intro x w rx rw
  exact ((ar.star x (p.send x)).mp (axis_star h he ne rx)).2.2 w rw

theorem restore_frame : Three Q e g i ↔ Auxiliary Q e g ∧ Reverser Q e g i := by
  refine ⟨fun k => ⟨base_auxiliary k,has_reverser k⟩,?_⟩
  rintro ⟨a,rev⟩
  obtain ⟨p,pr,tests⟩ := auxiliary_moves h a
  exact pressure_iff.mp ⟨fun _ => p.grid,fun _ => ⟨h.no_box,tests⟩,
    fun _ => ⟨p,auxiliary_reflection h a rev,pr⟩⟩

theorem exchange_marks (k : Three Q e g j) : Three Q e g i := by
  have ar := agreement_of_three h k
  obtain ⟨_,m,_,_,_,neg,roots,_⟩ := h.orientations
  obtain ⟨_,n,_,_,_,opp,other,marks⟩ := k.orientations
  have eq : m=n := term_single k (t:=.neg .one) ⟨e,rfl,(ar.opposite _ _).mp neg⟩ ⟨e,rfl,opp⟩
  have sq := (ar.times i i m).mp ((roots i).mpr (.inl rfl))
  exact (marks i).mpr ((other i).mp (eq ▸ sq))

theorem compatible_marks : Three Q e g j ↔
    Auxiliary Q e g ∧ Reverser Q e g i ∧ Three Q e f j :=
  ⟨fun k => ⟨base_auxiliary k,has_reverser (exchange_marks h k),exchange_marks k h⟩,
   fun ⟨a,rev,k⟩ => exchange_marks k ((restore_frame h).mpr ⟨a,rev⟩)⟩

theorem calibrated_frame (ho : Origin Q o) : Three Q e g i ↔
    Plus Q e g o e e ∧ Plus Q e g e o e ∧ Reverser Q e g i := by
  apply (restore_frame h).trans
  exact (and_congr (auxiliary_checks h ho) Iff.rfl).trans and_assoc

#print axioms auxiliary_moves
#print axioms auxiliary_reflection
#print axioms restore_frame
#print axioms compatible_marks
#print axioms calibrated_frame
end Concise.NativeIncidenceDiagram.LocalBook.Profile
