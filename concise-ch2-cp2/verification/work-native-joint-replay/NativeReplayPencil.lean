import NativePolarSolution

/-! Restrict the chord condition to a chord with an endpoint on the
first radial. The swap test omits the first-coordinate zero case, and
there is no assumption about competing values of an addition. -/
set_option genInjectivity false
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (Grid Origin Radial AddPoint ChartMap)
open NativeCompletedScalarAlgebra (Scalar)
variable {X : Type} {Q : X → X → Prop} {e f : X}

structure LeanPencils (Q : X → X → Prop) (e f : X) : Prop where
  cover : ∀ x, ∃ a b, Grid Q e f a b x
  strip : ∀ a o x, Origin Q o → Grid Q e f a o x → x=a
  reverse : ∀ x a, Radial Q e a → Q x a → Q a x
  swap : ∀ a b c d x y u v, Grid Q e f a b x → Grid Q e f c d y →
    Grid Q e f b a u → Grid Q e f d c v →
    (Origin Q b ∨ Origin Q c ∨ Origin Q d) → Q x y → Q u v
  lines : ∀ y x z w u v a, (Radial Q e x ∨ Radial Q e z) → Q x y → Q z y →
    AddPoint Q e f x w z → Scale Q e f a w u → AddPoint Q e f x u v → Q v y

theorem Pencils.leanPencils (h : Pencils Q e f) : LeanPencils Q e f :=
  ⟨h.cover,h.strip,h.reverse,fun _ _ _ _ _ _ _ _ g k u v hz =>
    h.swap _ _ _ _ _ _ _ _ g k u v (.inr hz),fun _ _ _ _ _ _ _ _ => h.lines _ _ _ _ _ _ _⟩

theorem chart_leanPencils (C : ChartMap Q) : LeanPencils Q C.E C.F :=
  (chart_pencils C).leanPencils

theorem LeanPencils.vertical_probe (h : LeanPencils Q e f) {a b x y t o z : X}
    (hx : Grid Q e f a b x) (hy : Grid Q e f b a y)
    (ho : Origin Q o) (ht : Grid Q e f t o t) (hz : Grid Q e f o t z) :
    Q b t ↔ Q x z := by
  refine (hy.2.2.1 t ht.1).trans ⟨?_,?_⟩
  · exact h.swap _ _ _ _ _ _ _ _ hy ht hx hz (.inr (.inr ho))
  · exact h.swap _ _ _ _ _ _ _ _ hx hz hy ht (.inr (.inl ho))

/-- Distinguish the second coordinate one from zero before the axis
has been identified or even shown to be spanned by its labels. -/
theorem LeanPencils.off_axis (p : LeanPencils Q e f) {s : Scalar → X} {b : Scalar}
    (ha : ∀ a b, ∃ x, Grid Q e f (s a) (s b) x) (hz : Origin Q (s 0))
    (he : Q (s 1) (s (-1))) (h : Grid Q e f (s b) (s 1) (s b)) : False := by
  have axis (t : Scalar) : Grid Q e f (s t) (s 0) (s t) := by
    obtain ⟨x,hx⟩ := ha t 0
    exact (p.strip _ _ _ hz hx) ▸ hx
  obtain ⟨u,hu⟩ := ha 1 b
  obtain ⟨v,hv⟩ := ha 0 b
  obtain ⟨z,hz'⟩ := ha 0 (-1)
  exact hz _ ((p.vertical_probe (axis b) hv hz (axis _) hz').mpr
    ((p.vertical_probe h hu hz (axis _) hz').mp he))

#print axioms LeanPencils
#print axioms chart_leanPencils
#print axioms LeanPencils.vertical_probe
#print axioms LeanPencils.off_axis
end Concise.NativeIncidenceDiagram
