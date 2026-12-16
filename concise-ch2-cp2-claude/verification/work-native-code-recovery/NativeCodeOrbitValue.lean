import NativeCodeOrbitGroup

/-! Exact values on the nine displayed points, using pairs of integers.
All comparisons below are finite. The reflected table is the polynomial
1 − ⟨x,y⟩ on the same coordinates, with no domain or analytic claim. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit

abbrev Pair := Int × Int

def plus (z w : Pair) : Pair := (z.1 + w.1,z.2 + w.2)

def minus (z w : Pair) : Pair := (z.1 - w.1,z.2 - w.2)

def times (z w : Pair) : Pair := (z.1*w.1 - z.2*w.2,z.1*w.2 + z.2*w.1)

def conj (z : Pair) : Pair := (z.1,-z.2)

def cube (z : Pair) : Pair := times (times z z) z

def Phase.eval : Phase → Pair
  | .p0 => (1,0)
  | .p1 => (0,1)
  | .p2 => (-1,0)
  | .p3 => (0,-1)

theorem phase_step (r : Phase) : (next r).eval = times (0,1) r.eval := by cases r <;> rfl

def Pt.coords : Pt → Pair × Pair
  | .origin => ((0,0),(0,0))
  | .A r => (r.eval,(0,0))
  | .B r => (r.eval,r.eval)

def inner (x y : Pt) : Pair :=
  plus (times (conj x.coords.1) y.coords.1) (times (conj x.coords.2) y.coords.2)

def Val.eval : Val → Pair
  | .unit => (1,0)
  | .one .p0 => (2,0)
  | .one .p1 => (1,1)
  | .one .p2 => (0,0)
  | .one .p3 => (1,-1)
  | .two .p0 => (3,0)
  | .two .p1 => (1,2)
  | .two .p2 => (-1,0)
  | .two .p3 => (1,-2)

def reflect (v : Val) := rotate (rotate v)

theorem rotate_value (v : Val) :
    (rotate v).eval = plus (1,0) (times (0,1) (minus v.eval (1,0))) := by
  cases v <;> repeat' (first | rfl | rename_i t; cases t)

theorem reflect_value (v : Val) : (reflect v).eval = minus (2,0) v.eval := by
  cases v <;> repeat' (first | rfl | rename_i t; cases t)

theorem reflect_twice (v : Val) : reflect (reflect v) = v := by
  cases v <;> repeat' (first | rfl | rename_i t; cases t)

theorem compact_value (x y : Pt) : (K x y).eval = plus (1,0) (inner x y) := by
  cases x <;> cases y <;> repeat' (first | rfl | rename_i t; cases t)

theorem dual_value (x y : Pt) : (reflect (K x y)).eval = minus (1,0) (inner x y) := by
  cases x <;> cases y <;> repeat' (first | rfl | rename_i t; cases t)

theorem Val.eval_injective (u v : Val) : u.eval = v.eval → u=v := by
  cases u <;> cases v <;> repeat' (first | decide | rename_i t; cases t)

theorem Val.cube_injective (u v : Val) : cube u.eval = cube v.eval → u=v := by
  cases u <;> cases v <;> repeat' (first | decide | rename_i t; cases t)

theorem compact_zero (x y : Pt) : Q x y ↔ plus (1,0) (inner x y) = (0,0) := by
  rw [← compact_value]
  exact ⟨fun h => congrArg Val.eval h,Val.eval_injective _ zeroVal⟩

theorem cubic_iff (g : Pt → Pt) :
    (∀ x y, cube (plus (1,0) (inner (g x) (g y))) = cube (plus (1,0) (inner x y))) ↔
      Preserves g := by
  constructor
  · intro h x y
    apply Val.cube_injective
    rw [compact_value,compact_value]
    exact h x y
  · intro h x y
    rw [← compact_value,← compact_value,h x y]

theorem dual_cubic_iff (g : Pt → Pt) :
    (∀ x y, cube (minus (1,0) (inner (g x) (g y))) = cube (minus (1,0) (inner x y))) ↔
      Preserves g := by
  constructor
  · intro h x y
    have eq := h x y
    rw [← dual_value,← dual_value] at eq
    have v := congrArg reflect (Val.cube_injective _ _ eq)
    rw [reflect_twice,reflect_twice] at v
    exact v
  · intro h x y
    rw [← dual_value,← dual_value,h x y]

theorem classify_cubic (g : Pt → Pt) :
    (∀ x y, cube (plus (1,0) (inner (g x) (g y))) = cube (plus (1,0) (inner x y))) ↔
      (∀ x, g x=x) ∨ (∀ x, g x=turn x) ∨ (∀ x, g x=turn (turn x)) ∨
      (∀ x, g x=turn (turn (turn x))) :=
  (cubic_iff g).trans (classify_iff g)

#print axioms phase_step
#print axioms rotate_value
#print axioms reflect_value
#print axioms reflect_twice
#print axioms compact_value
#print axioms dual_value
#print axioms Val.eval_injective
#print axioms Val.cube_injective
#print axioms compact_zero
#print axioms cubic_iff
#print axioms dual_cubic_iff
#print axioms classify_cubic
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit
