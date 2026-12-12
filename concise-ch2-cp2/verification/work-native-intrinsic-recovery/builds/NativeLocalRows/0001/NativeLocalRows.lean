import NativeLocalRayExact
import NativeLocalSpan

/-! Grid labels distinguish precisely the incidence rows. Equal rows
preserve both pencil tests, and the exact pairing determines every
entry of a row from its two labels. -/
set_option genInjectivity false
namespace Concise.NativeIncidenceDiagram.LeanPencils
open NativeIncidencePlane (Grid)
open NativeCompletedScalarAlgebra (Scalar)
variable {X : Type} {Q : X → X → Prop} {e f : X} {s : Scalar → X}

theorem same_rows (p : LeanPencils Q e f) (pr : Projection Q e f) (h : AxisData Q e f s)
    {a b c d : Scalar} {x y : X}
    (hx : Grid Q e f (s a) (s b) x) (hy : Grid Q e f (s c) (s d) y) :
    (∀ z, Q x z ↔ Q y z) ↔ a=c ∧ b=d := by
  constructor
  · intro eq
    obtain ⟨ha,hb,he,k,w,hk,hw,hs,hf⟩ := hx
    exact p.labels h ⟨ha,hb,fun z hz => (he z hz).trans (eq z),
      k,w,hk,hw,hs,fun z hz => (eq z).symm.trans (hf z hz)⟩ hy
  · rintro ⟨rfl,rfl⟩ z
    obtain ⟨_,_,hz⟩ := p.cover z
    obtain ⟨_,rfl⟩ := h.spans _ hz.1
    obtain ⟨_,rfl⟩ := h.spans _ hz.2.1
    exact (p.exact_grid pr h hx hz).trans (p.exact_grid pr h hy hz).symm

#print axioms same_rows
end Concise.NativeIncidenceDiagram.LeanPencils
