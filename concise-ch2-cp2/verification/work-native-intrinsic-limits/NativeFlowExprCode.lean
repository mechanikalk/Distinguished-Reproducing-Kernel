import NativeFlowBase

/-! A shift expression gives a finite code by recursion on its syntax.
There is no need to select a simultaneous map from terms to points. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow
open Seed
open NativeIncidencePlane (Origin Radial Plus Times Inverse Opposite Numeral)
open PencilMoves (zero_axis product_axis)
variable {X : Type} {Q : X → X → Prop} {e f i x y z : X}

def toCode (h : Three Q e f i) : Expr → GaussianCode
  | .zero => ⟨0,0,0⟩
  | .unit => ⟨1,0,0⟩
  | .imag => ⟨0,1,0⟩
  | .shift a b => cadd h (toCode h a) (mateCode h (toCode h b))

theorem toCode_value (h : Three Q e f i) {t : Expr} (v : t.Value Q e i x) :
    PointEncoded Q e f i (toCode h t) x := by
  induction t generalizing x with
  | zero => exact CodeDraw.zero h v
  | unit => exact (show x=e from v).symm ▸ CodeDraw.one h
  | imag => exact (show x=i from v).symm ▸ CodeDraw.imag h
  | shift a b ha hb =>
    obtain ⟨u,w,au,bw,s⟩ := v
    obtain ⟨_,g,j⟩ := shift_label h ⟨u,_,ha au⟩ ⟨w,_,hb bw⟩
    exact g.unique h s ▸ j

theorem toCode_iff (h : Three Q e f i) (t : Expr) (x : X) :
    PointEncoded Q e f i (toCode h t) x ↔ t.Value Q e i x := by
  refine ⟨?_,toCode_value h⟩
  intro g
  obtain ⟨_,_,v,_⟩ := t.value h
  exact h.code_unique (toCode_value h v) g ▸ v

#print axioms toCode
#print axioms toCode_value
#print axioms toCode_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow
