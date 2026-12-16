import NativeFrameOperators
import NativeFrameTranslate

/-! The scalar addition graph is the restriction of an incidence-only
point operation. One labelled point suffices to read the full arithmetic
and both metrics. Keeping a numerical output fixed does not require
keeping the input site with that label fixed. -/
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


def ProjectivePlus (Q : X → X → Prop) (e x y z : X) :=
  Radial Q e x ∧ Radial Q e y ∧ Radial Q e z ∧ IntrinsicSum Q x y z

theorem projective_plus (h : Three Q e f i) (x y z : X) :
    ProjectivePlus Q e x y z ↔ Plus Q e f x y z := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  constructor
  · rintro ⟨rx,ry,rz,sum⟩
    obtain ⟨_,_,_,_,_,_,gx,gy,add,_,gz⟩ := (intrinsic_sum h x y z).mpr sum
    obtain ⟨rfl,_⟩ := p.point_labels r gx (p.on_axis rx ho)
    obtain ⟨rfl,_⟩ := p.point_labels r gy (p.on_axis ry ho)
    obtain ⟨rfl,_⟩ := p.point_labels r gz (p.on_axis rz ho)
    exact add
  · intro add
    obtain ⟨rx,ry,_⟩ := ((p.vertical ho).mpr add).axes
    exact ⟨rx,ry,add.1,(intrinsic_sum h x y z).mp
      ⟨_,_,_,_,_,_,p.on_axis rx ho,p.on_axis ry ho,add,
        p.plus_zero (zero_axis ho) ho,p.on_axis add.1 ho⟩⟩

namespace Observation

def projective (Q : X → X → Prop) (e : X) : Observation X :=
  ⟨Q,fun x y => Origin Q x ∧ y=e⟩

theorem projective_based (h : Three Q e f i) : (projective Q e).Based e f i :=
  ⟨h,fun _ _ => Iff.rfl⟩

theorem projective_decoded (h : Three Q e f i) : Decoded (projective Q e) Q e f :=
  decoded_self (projective_based h)

theorem projective_agreement (h : Three Q e f i) (x y z : X) :
    ((projective Q e).addPoint x y z ↔ IntrinsicSum Q x y z) ∧
    ((projective Q e).plus x y z ↔ ProjectivePlus Q e x y z) :=
  ⟨((projective_decoded h).addPoint x y z).trans (intrinsic_sum h x y z),
   ((projective_decoded h).plus x y z).trans (projective_plus h x y z).symm⟩

end Observation

/-- At least two different output rows occur as images of the first
unit under pairing symmetries. Neither central phase selects its sign. -/
theorem unit_images (h : Three Q e f i) :
    ∃ j, Opposite Q e f i j ∧ ¬ SameRow Q i j ∧
      ∃ S T, SelectedMotion Q e f S ∧ SelectedMotion Q e f T ∧ S e i ∧ T e j := by
  obtain ⟨j,opp,ne,a,b,_⟩ := two_phases h
  have other : Three Q e f j := by
    obtain ⟨_,p,r,_,_⟩ := h.ground
    obtain ⟨_,_,_,⟨_,ho,m⟩,_,_,_,q⟩ := h.orientations
    obtain ⟨_,hw,n⟩ := id opp
    exact (q j).mpr (.inr (p.cancel ho (p.zero_unique hw ho ▸ n) m))
  obtain ⟨_,p,r,t,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  have l := h.imag_unit
  have k := other.imag_unit
  obtain ⟨_,ci,_⟩ := l
  obtain ⟨_,cj,_⟩ := k
  exact ⟨j,opp,fun eq => ne ((p.row_labels r t h.no_box (p.on_axis ci.1 ho)
    (p.on_axis cj.1 ho)).mp eq).1,_,_,a,b,phase_unit h,phase_unit other⟩

theorem unit_not_invariant (h : Three Q e f i) (V : X → Prop) (ve : V e)
    (inv : ∀ S, PairAction Q e f S → ∀ x y, S x y → V x → V y) :
    ∃ u v, V u ∧ V v ∧ ¬ SameRow Q u v := by
  obtain ⟨j,_,ne,S,T,a,b,u,v⟩ := unit_images h
  exact ⟨i,j,inv S a.1.1 e i u ve,inv T b.1.1 e j v ve,ne⟩

#print axioms projective_plus
#print axioms Observation.projective_decoded
#print axioms Observation.projective_agreement
#print axioms unit_not_invariant
end Concise.NativeIncidenceDiagram.LocalBook.Profile
