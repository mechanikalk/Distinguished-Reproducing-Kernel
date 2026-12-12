import NativePolarChords

/-! Purely geometric compatibility of the marked grid. Only its zero
strip is assumed to be single valued. A naming of the first axis is
tested in the forward direction on operation graphs. -/
set_option genInjectivity false
set_option maxHeartbeats 2400000
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (Origin Radial Grid Plus Times Conjugate ChartMap)
open NativeCompletedScalarAlgebra
variable {X : Type} {Q : X → X → Prop} {e f : X}

/-- The operations in this predicate ask only about points and incidence.
Exchange of axes is tested on incidence with one coordinate axis. -/
structure Pencils (Q : X → X → Prop) (e f : X) : Prop where
  cover : ∀ x, ∃ a b, Grid Q e f a b x
  strip : ∀ a o x, Origin Q o → Grid Q e f a o x → x=a
  zeroSum : ∀ a b o c, Origin Q o → Plus Q e f a b o → Plus Q e f a b c → Origin Q c
  reverse : ∀ x a, Radial Q e a → Q x a → Q a x
  swap : ∀ a b c d x y u v, Grid Q e f a b x → Grid Q e f c d y →
    Grid Q e f b a u → Grid Q e f d c v →
    (Origin Q a ∨ Origin Q b ∨ Origin Q c ∨ Origin Q d) → Q x y → Q u v
  lines : Chords Q e f

/-- No uniqueness, injectivity, plane map, pairing, inverse or norm
is required here. The labels refer to the one radial only. -/
structure AxisData (Q : X → X → Prop) (e f : X) (s : Scalar → X) : Prop where
  zero : Origin Q (s 0)
  one : s 1=e
  spans : ∀ x, Radial Q e x → ∃ a, s a=x
  add : ∀ a b, Plus Q e f (s a) (s b) (s (a+b))
  mul : ∀ a b, Times Q e f (s a) (s b) (s (a*b))
  star : ∀ a, Conjugate Q e f (s a) (s (NativeCompletedScalarAlgebra.star a))

theorem chart_axisData (C : ChartMap Q) : AxisData Q C.E C.F C.axisPoint := by
  refine ⟨(C.origin _).mpr rfl,rfl,?_,fun a b => (C.plus _ _ _).mpr rfl,
    fun a b => (C.times _ _ _).mpr rfl,fun a => (C.conjugate _ _).mpr rfl⟩
  intro x hx
  obtain ⟨a,ha⟩ := (C.axis _).mp hx
  exact ⟨a,ha.symm⟩

theorem chart_pencils (C : ChartMap Q) : Pencils Q C.E C.F := by
  refine ⟨?_,?_,?_,?_,?_,chart_chords C⟩
  · intro x
    obtain ⟨a,b,rfl⟩ := C.exists_xy x
    exact ⟨_,_,(C.grid a b _).mpr rfl⟩
  · intro a o x ho h
    obtain ⟨t,rfl⟩ := (C.axis _).mp h.1
    rw [(C.origin _).mp ho] at h
    exact (C.grid t 0 _).mp h
  · intro a b o c ho h g
    obtain ⟨x,_,hx,_⟩ := h.2
    obtain ⟨t,rfl⟩ := (C.axis _).mp hx.1
    obtain ⟨u,rfl⟩ := (C.axis _).mp hx.2.1
    rw [((C.plus t u c).mp g).trans ((C.plus t u o).mp h).symm]
    exact ho
  · intro x y _ h
    obtain ⟨a,b,rfl⟩ := C.exists_xy x
    obtain ⟨c,d,rfl⟩ := C.exists_xy y
    have he := congrArg star ((C.incident _ _ _ _).mp h)
    rw [star_add,star_one,star_add,star_mul,star_mul,star_involutive,star_involutive,star_zero] at he
    exact (C.incident _ _ _ _).mpr (by grind only)
  · intro a b c d x y u v hx hy hu hv _ h
    obtain ⟨p,q,rfl⟩ := C.exists_xy x
    obtain ⟨r,t,rfl⟩ := C.exists_xy y
    obtain ⟨rfl,rfl⟩ := (C.grid_xy _ _ _ _).mp hx
    obtain ⟨rfl,rfl⟩ := (C.grid_xy _ _ _ _).mp hy
    rw [(C.grid _ _ _).mp hu,(C.grid _ _ _).mp hv,C.incident]
    rw [C.incident] at h
    grind only

#print axioms Pencils
#print axioms chart_axisData
#print axioms chart_pencils
end Concise.NativeIncidenceDiagram
