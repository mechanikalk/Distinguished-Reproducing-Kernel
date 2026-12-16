import NativeDirectionSelect

/-! Compare the selection test with the earlier joint projective and
limit conditions. The stream tests refer only to the image of the
unit under a selected table symmetry. They remain explicit inputs. -/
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

def Returns (K : X → X → X → Prop) :=
  Raw K ∧ ∃ e f S, let Q := TableEdges K
    AxisAt K e f ∧ TableSelected K S ∧
    ∀ i, S e i → Basis.Coverage Q e i ∧ Basis.SelectedLimits Q e f i

theorem Returns.output (r : Returns K) :
    ∃ e f i S b, let Q := TableEdges K
      Basis.Intrinsic Q e f i ∧ Mobile Q e f i ∧
      TableSelected K S ∧ S e i ∧ PresentsPhase Q e f i S ∧
      Recognized K e f i ∧ (Pole K ↔ b=false) ∧ Agree K (Dual Q e b) := by
  obtain ⟨k,e,f,S,ax,sel,test⟩ := r
  obtain ⟨i,first,_,_,m,orbit,phase⟩ := k.orient ax sel
  obtain ⟨c,l⟩ := test i first
  obtain ⟨b,t,a⟩ := k.at_axis ax
  exact ⟨e,f,i,S,b,⟨(mobile_iff.mp m).1,orbit,c,l⟩,m,sel,first,phase,recognize m.panel a,t,a⟩

theorem returns_iff : Returns K ↔ Basis.CenteredTable K := by
  constructor
  · intro r
    obtain ⟨e,f,i,_,_,h,m,_,_,_,u,_,_⟩ := r.output
    obtain ⟨o,row⟩ := (u.unit e).mpr rfl
    refine ⟨⟨⟨o,e,e,row e⟩,?_,?_,u.again⟩,?_⟩
    · intro x y a b xa yb
      exact ((u.unit a).mp ⟨x,xa⟩).trans ((u.unit b).mp ⟨y,yb⟩).symm
    · intro x a xa
      obtain rfl := (u.unit a).mp ⟨x,xa⟩
      exact ⟨f,i,h⟩
    · intro x a xa
      obtain rfl := (u.unit a).mp ⟨x,xa⟩
      exact (mobile_iff.mp m).2
  · intro k
    obtain ⟨e,f,i,b,h,c,u,_,a⟩ := k.output
    have m := mobile_iff.mpr ⟨h.geometry,c⟩
    have g := selected_phase h.turning m.bootstrap.clean
    refine ⟨projective_iff.mpr k.projective,e,f,_,⟨(u.unit e).mpr rfl,m.plane⟩,
      (selected_iff m.panel m.bootstrap.clean b a).mpr g,?_⟩
    intro j first
    obtain rfl := unit_unique m.panel m.bootstrap.clean g first (selected_unit h.turning)
    exact ⟨h.cover,h.limits⟩

theorem returns_channel : Returns K ↔
    ∃ A b, Basis.RecognizedReading A ∧ Agree K (Flow.Signed A b) :=
  returns_iff.trans Basis.single_channel

#print axioms Returns.output
#print axioms returns_iff
#print axioms returns_channel
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction
