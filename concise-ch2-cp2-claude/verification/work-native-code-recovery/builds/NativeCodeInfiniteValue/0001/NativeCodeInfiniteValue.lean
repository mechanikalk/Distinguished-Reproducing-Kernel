import NativeCodeInfinite
import NativeCodeOrbitValue

/-! The sparse inner product uses the two-coordinate formula inside
each block and vanishes between different blocks. The compact and
reflected cubic values each recover the table on this restricted set. -/
set_option genInjectivity false
set_option maxHeartbeats 2400000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Many
open Orbit (Val Pair plus minus cube reflect zeroVal)

def inner (x y : Pt) : Pair :=
  if block x=block y then Orbit.inner (tag x) (tag y) else (0,0)

theorem compact_value (x y : Pt) : (K x y).eval = plus (1,0) (inner x y) := by
  unfold K inner
  by_cases h : block x=block y
  · rw [if_pos h,if_pos h]
    exact Orbit.compact_value _ _
  · rw [if_neg h,if_neg h]
    rfl

theorem dual_value (x y : Pt) : (reflect (K x y)).eval = minus (1,0) (inner x y) := by
  unfold K inner
  by_cases h : block x=block y
  · rw [if_pos h,if_pos h]
    exact Orbit.dual_value _ _
  · rw [if_neg h,if_neg h]
    rfl

theorem compact_zero (x y : Pt) : Q x y ↔ plus (1,0) (inner x y)=(0,0) := by
  rw [← compact_value]
  exact ⟨fun h => congrArg Val.eval h,Val.eval_injective _ zeroVal⟩

theorem cubic_iff (g : Pt → Pt) :
    (∀ x y, cube (plus (1,0) (inner (g x) (g y))) = cube (plus (1,0) (inner x y))) ↔
      Whole.Preserves K g := by
  constructor
  · intro h x y
    apply Val.cube_injective
    rw [compact_value,compact_value]
    exact h x y
  · intro h x y
    rw [← compact_value,← compact_value,h x y]

theorem dual_cubic_iff (g : Pt → Pt) :
    (∀ x y, cube (minus (1,0) (inner (g x) (g y))) = cube (minus (1,0) (inner x y))) ↔
      Whole.Preserves K g := by
  constructor
  · intro h x y
    have eq := h x y
    rw [← dual_value,← dual_value] at eq
    have v := congrArg reflect (Val.cube_injective _ _ eq)
    rw [Orbit.reflect_twice,Orbit.reflect_twice] at v
    exact v
  · intro h x y
    rw [← dual_value,← dual_value,h x y]

theorem cubic_symmetry (g : Pt → Pt) :
    Whole.Symmetry (fun x y => cube (plus (1,0) (inner x y))) g ↔ Whole.Symmetry K g :=
  ⟨fun h => ⟨(cubic_iff g).mp h.preserves,h.inj,h.onto⟩,
   fun h => ⟨(cubic_iff g).mpr h.preserves,h.inj,h.onto⟩⟩

theorem dual_cubic_symmetry (g : Pt → Pt) :
    Whole.Symmetry (fun x y => cube (minus (1,0) (inner x y))) g ↔ Whole.Symmetry K g :=
  ⟨fun h => ⟨(dual_cubic_iff g).mp h.preserves,h.inj,h.onto⟩,
   fun h => ⟨(dual_cubic_iff g).mpr h.preserves,h.inj,h.onto⟩⟩

#print axioms inner
#print axioms compact_value
#print axioms dual_value
#print axioms compact_zero
#print axioms cubic_iff
#print axioms dual_cubic_iff
#print axioms cubic_symmetry
#print axioms dual_cubic_symmetry
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Many
