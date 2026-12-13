import ThroughKernel

/-!
A domain generated directly by sections of the kernel. No admissible input
table or ambient matrix unit is a generator. Each output that survives
multiplication by H on both sides has an explicit finite expansion.
-/
set_option genInjectivity false
namespace Concise.NativeIncidenceDiagram.SymmetryTest.Joint
variable {X : Type} {xs : List X} {H A : Kernel X} {w : Mass X}

/-- Pair the column at i with the row at j. -/
def dyad (H : Kernel X) (i j : X) : Kernel X := fun x y => H x i * H j y

/-- The least rational linear space containing these section products. -/
inductive Generated (H : Kernel X) : Kernel X → Prop where
  | zero : Generated H (fun _ _ => 0)
  | «section» (i j : X) : Generated H (dyad H i j)
  | add {A B : Kernel X} : Generated H A → Generated H B → Generated H (fun x y => A x y + B x y)
  | scale (r : Rat) {A : Kernel X} : Generated H A → Generated H (fun x y => r * A x y)

private theorem sum_scale_eq {f g : X → Rat} {r : Rat} (xs : List X)
    (h : ∀ z, f z = r * g z) :
    (xs.map f).sum = r * (xs.map g).sum := by
  induction xs with
  | nil => exact (Rat.mul_zero _).symm
  | cons z zs ih =>
    simp only [List.map_cons,List.sum_cons,ih,h z]
    grind only

private theorem sum_add_eq {f g k : X → Rat} (xs : List X)
    (h : ∀ z, f z = g z + k z) :
    (xs.map f).sum = (xs.map g).sum + (xs.map k).sum := by
  induction xs with
  | nil => exact (Rat.add_zero _).symm
  | cons z zs ih =>
    simp only [List.map_cons,List.sum_cons,ih,h z]
    grind only

private theorem sum_zero_eq {f : X → Rat} (xs : List X) (h : ∀ z, f z = 0) :
    (xs.map f).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons z zs ih => simp only [List.map_cons,List.sum_cons,ih,h z,Rat.zero_add]

/-- Reproduction of the sections gives both unit laws for each generator. -/
theorem dyad_supported (fix : product xs w H H = H) (i j : X) :
    supported (product xs w) H (dyad H i j) := by
  constructor
  · funext x y
    calc
      product xs w H (dyad H i j) x y = H j y * product xs w H H x i := by
        unfold product dyad
        apply sum_scale_eq
        intro z
        grind only
      _ = dyad H i j x y := by rw [fix]; exact Rat.mul_comm _ _
  · funext x y
    calc
      product xs w (dyad H i j) H x y = H x i * product xs w H H j y := by
        unfold product dyad
        apply sum_scale_eq
        intro z
        grind only
      _ = dyad H i j x y := by rw [fix]; rfl

theorem Generated.supported_by (gen : Generated H A) (fix : product xs w H H = H) :
    supported (product xs w) H A := by
  induction gen with
  | zero =>
    constructor <;> funext x y <;> unfold product <;>
      apply sum_zero_eq <;> intro z <;> grind only
  | «section» i j => exact dyad_supported fix i j
  | @add P Q _ _ hp hq =>
    constructor
    · funext x y
      change _ = P x y + Q x y
      conv => rhs; rw [← hp.1,← hq.1]
      unfold product
      apply sum_add_eq
      intro z
      grind only
    · funext x y
      change _ = P x y + Q x y
      conv => rhs; rw [← hp.2,← hq.2]
      unfold product
      apply sum_add_eq
      intro z
      grind only
  | @scale r P _ hp =>
    constructor
    · funext x y
      change _ = r * P x y
      conv => rhs; rw [← hp.1]
      unfold product
      apply sum_scale_eq
      intro z
      grind only
    · funext x y
      change _ = r * P x y
      conv => rhs; rw [← hp.2]
      unfold product
      apply sum_scale_eq
      intro z
      grind only

theorem Generated.sum (ys : List X) (F : X → Kernel X) (h : ∀ i, Generated H (F i)) :
    Generated H (fun x y => (ys.map (fun i => F i x y)).sum) := by
  induction ys with
  | nil => exact .zero
  | cons z zs ih => exact .add (h z) ih

/-- Explicit expansion with coefficient w(i) A(i,j) w(j). -/
theorem sandwich_expansion (xs : List X) (w : Mass X) (H A : Kernel X) :
    product xs w (product xs w H A) H =
      fun x y => (xs.map (fun j => (xs.map (fun i =>
        (w i * A i j * w j) * dyad H i j x y)).sum)).sum := by
  funext x y
  unfold product
  apply congrArg List.sum
  apply congrArg (fun f => xs.map f)
  funext j
  change (xs.map (fun i => H x i * w i * A i j)).sum * w j * H j y = _
  rw [Rat.mul_assoc,Rat.mul_comm]
  symm
  apply sum_scale_eq
  intro i
  unfold dyad
  grind only

theorem generated_sandwich (xs : List X) (w : Mass X) (H A : Kernel X) :
    Generated H (product xs w (product xs w H A) H) := by
  rw [sandwich_expansion]
  exact Generated.sum xs
    (fun j x y => (xs.map (fun i => (w i * A i j * w j) * dyad H i j x y)).sum)
    (fun j => Generated.sum xs (fun i x y => (w i * A i j * w j) * dyad H i j x y)
      (fun i => Generated.scale _ (.section i j)))

/-- Exact equality of the generated space and the two-sided fixed space.
The implication from support to generation does not require idempotence. -/
theorem generated_iff_supported (fix : product xs w H H = H) :
    Generated H A ↔ supported (product xs w) H A := by
  constructor
  · exact fun gen => gen.supported_by fix
  · intro h
    have gen := generated_sandwich xs w H A
    rw [h.1,h.2] at gen
    exact gen

#print axioms dyad_supported
#print axioms Generated.supported_by
#print axioms Generated.sum
#print axioms sandwich_expansion
#print axioms generated_sandwich
#print axioms generated_iff_supported
end Concise.NativeIncidenceDiagram.SymmetryTest.Joint
