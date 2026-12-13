import NativeFrameTable

/-! Read three entries after forming the additive inverse and double
of the first site by incidence alone. Output labels remain points
on the input carrier. -/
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

variable {K : X → X → X → Prop} {S : X → X → Prop}

def Samples (Q : X → X → Prop) (K : X → X → X → Prop) (x y z w l : X) :=
  ∃ o a b, Origin Q o ∧ IntrinsicSum Q x a o ∧ IntrinsicSum Q x x b ∧
    K x y z ∧ K a y w ∧ K b y l

theorem samples_exist (h : RealizesKernel Q e f i K) (x y : X) :
    ∃ z w l, Samples Q K x y z w l := by
  obtain ⟨_,p,r,t,_⟩ := h.1.ground
  obtain ⟨o,ho⟩ := r.origin
  obtain ⟨a,ha,_⟩ := p.point_inverse r t h.1.no_box ho x
  obtain ⟨b,hb⟩ := p.point_add r x x
  have read (d : X) : ∃ z, K d y z := by
    obtain ⟨z,_,val,_⟩ := compact_value h.1 d y
    exact ⟨z,(h.2 _ _ _).mpr val⟩
  obtain ⟨_,z⟩ := read x
  obtain ⟨_,w⟩ := read a
  obtain ⟨_,l⟩ := read b
  exact ⟨_,_,_,o,a,b,ho,(intrinsic_sum h.1 _ _ _).mpr ha,(intrinsic_sum h.1 _ _ _).mpr hb,z,w,l⟩

theorem Bridge.samples (d : Bridge Q Q S) (c : KeepsLabels K S)
    (sx : S x u) (sy : S y v) (g : Samples Q K x y z w l) : Samples Q K u v z w l := by
  obtain ⟨o,a,b,ho,ha,hb,cz,cw,cl⟩ := g
  obtain ⟨_,so⟩ := d.left o
  obtain ⟨_,sa⟩ := d.left a
  obtain ⟨_,sb⟩ := d.left b
  exact ⟨_,_,_,(d.origin so).mp ho,(d.intrinsic sx sa so).mp ha,(d.intrinsic sx sx sb).mp hb,
    (c sx sy _).mp cz,(c sa sy _).mp cw,(c sb sy _).mp cl⟩

#print axioms samples_exist
#print axioms Bridge.samples
end Concise.NativeIncidenceDiagram.LocalBook.Profile
