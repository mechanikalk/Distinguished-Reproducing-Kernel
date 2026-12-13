import Domain

/-!
Linear identities for the finite weighted product, and a nonzero diagonal
entry for every nonzero symmetric projection with positive masses.
-/
set_option genInjectivity false
namespace Concise.NativeIncidenceDiagram.SymmetryTest.Joint
variable {X : Type}

theorem mul_sub_left (xs : List X) (w : Mass X) (A B C : Kernel X) :
    product xs w (fun x y => A x y - B x y) C =
      fun x y => product xs w A C x y - product xs w B C x y := by
  funext x y
  unfold product
  induction xs with
  | nil => simp only [List.map_nil,List.sum_nil]; grind only
  | cons z zs ih => simp only [List.map_cons,List.sum_cons,ih]; grind only

theorem mul_sub_right (xs : List X) (w : Mass X) (A B C : Kernel X) :
    product xs w A (fun x y => B x y - C x y) =
      fun x y => product xs w A B x y - product xs w A C x y := by
  funext x y
  unfold product
  induction xs with
  | nil => simp only [List.map_nil,List.sum_nil]; grind only
  | cons z zs ih => simp only [List.map_cons,List.sum_cons,ih]; grind only

theorem mul_scale_left (xs : List X) (w : Mass X) (r : Rat) (A B : Kernel X) :
    product xs w (fun x y => r * A x y) B = fun x y => r * product xs w A B x y := by
  funext x y
  unfold product
  induction xs with
  | nil => exact (Rat.mul_zero _).symm
  | cons z zs ih => simp only [List.map_cons,List.sum_cons,ih]; grind only

theorem mul_zero_left (xs : List X) (w : Mass X) (A : Kernel X) :
    product xs w (fun _ _ => 0) A = fun _ _ => 0 := by
  funext x y
  unfold product
  induction xs with
  | nil => rfl
  | cons z zs ih => simp only [List.map_cons,List.sum_cons,ih]; grind only

theorem mul_zero_right (xs : List X) (w : Mass X) (A : Kernel X) :
    product xs w A (fun _ _ => 0) = fun _ _ => 0 := by
  funext x y
  unfold product
  induction xs with
  | nil => rfl
  | cons z zs ih => simp only [List.map_cons,List.sum_cons,ih]; grind only

variable {xs : List X} {w : Mass X} {H : Kernel X}

private theorem term_le (xs : List X) (f : X → Rat) (hn : ∀ x, 0 ≤ f x) :
    0 ≤ (xs.map f).sum ∧ ∀ x ∈ xs, f x ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp only [List.map_nil,List.sum_nil,List.not_mem_nil]; grind only
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    have hx := hn x
    refine ⟨Rat.add_nonneg hx ih.1,?_⟩
    intro y h
    rcases List.mem_cons.mp h with rfl|m
    · have h0 := ih.1
      grind only
    · have le := ih.2 y m
      grind only

/-- A zero diagonal forces each weighted square in that row to vanish.
The sum is over actual sites, so a zero diagonal throughout forces H = 0. -/
theorem diagonal_witness (enum : Enumeration xs) (pos : ∀ x, 0 < w x)
    (sym : ∀ x y, H x y = H y x) (fix : product xs w H H = H)
    (ne : H ≠ fun _ _ => 0) : ∃ i, H i i ≠ 0 := by
  apply Classical.byContradiction
  intro bad
  apply ne
  funext x y
  have zero : H x x = 0 := Classical.byContradiction (fun h => bad ⟨x,h⟩)
  let f := fun z => H x z * w z * H z x
  have nonneg (z : X) : 0 ≤ f z := by
    have sq : 0 ≤ H x z * H x z := by
      rcases Rat.nonneg_total (H x z) with a|a
      · exact Rat.mul_nonneg a a
      · have q := Rat.mul_nonneg a a
        grind only
    have eq : f z = H x z * H x z * w z := by
      unfold f
      rw [sym z x]
      grind only
    rw [eq]
    exact Rat.mul_nonneg sq (Rat.le_of_lt (pos z))
  have small := (term_le xs f nonneg).2 y (enum.full y)
  have total : (xs.map f).sum = 0 := (congrFun (congrFun fix x) x).trans zero
  rw [total] at small
  have term : f y = 0 := by have h := nonneg y; grind only
  unfold f at term
  rw [sym y x] at term
  rcases Rat.mul_eq_zero.mp term with eq|eq
  · exact (Rat.mul_eq_zero.mp eq).resolve_right (Rat.ne_of_gt (pos y))
  · exact eq

#print axioms mul_sub_left
#print axioms mul_sub_right
#print axioms mul_scale_left
#print axioms mul_zero_left
#print axioms mul_zero_right
#print axioms diagonal_witness
end Concise.NativeIncidenceDiagram.SymmetryTest.Joint
