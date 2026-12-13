import Dyads
import Weights

/-!
The generated multiplication cannot distinguish two measures returning H.
A left dyad uses only the reproduced row of its right operand. No
relabeling hypothesis enters the general result. For the six-site model
the explicit alternative masses fail the separate motion test.
-/
set_option genInjectivity false
namespace Concise.NativeIncidenceDiagram.SymmetryTest
namespace Joint
variable {X : Type} {xs : List X} {H A B : Kernel X} {u v : Mass X}

private theorem move_scale (xs : List X) {f g : X → Rat} {r : Rat}
    (h : ∀ i, f i = r * g i) : (xs.map f).sum = r * (xs.map g).sum := by
  induction xs with
  | nil => exact (Rat.mul_zero _).symm
  | cons i is ih =>
    simp only [List.map_cons,List.sum_cons,h i,ih]
    grind only

private theorem scale_first (xs : List X) (w : Mass X) (A B : Kernel X) (r : Rat) (x y : X) :
    product xs w (fun i j => r * A i j) B x y = r * product xs w A B x y := by
  unfold product
  apply move_scale
  intro z
  grind only

private theorem add_first (xs : List X) (w : Mass X) (A A' B : Kernel X) (x y : X) :
    product xs w (fun i j => A i j + A' i j) B x y =
      product xs w A B x y + product xs w A' B x y := by
  induction xs with
  | nil => exact (Rat.add_zero _).symm
  | cons z zs ih =>
    unfold product at *
    simp only [List.map_cons,List.sum_cons,ih]
    grind only

/-- A dyad times an admissible table returns a section times a row. -/
theorem dyad_product (hu : product xs u H H = H) (b : Generated H B) (i j x y : X) :
    product xs u (dyad H i j) B x y = H x i * B j y := by
  calc
    _ = H x i * product xs u H B j y := by
      unfold product dyad
      apply move_scale
      intro z
      grind only
    _ = H x i * B j y := by rw [(b.supported_by hu).1]

/-- On two generators even the multiplication constants are entries of H. -/
theorem dyads_multiply (hu : product xs u H H = H) (i j k l : X) :
    product xs u (dyad H i j) (dyad H k l) = fun x y => H j k * dyad H i l x y := by
  funext x y
  rw [dyad_product hu (.section k l)]
  unfold dyad
  grind only

theorem generated_product_independent (hu : product xs u H H = H)
    (hv : product xs v H H = H) (a : Generated H A) (b : Generated H B) :
    product xs u A B = product xs v A B := by
  induction a with
  | zero =>
    have eq (w : Mass X) (x y : X) : product xs w (fun _ _ => 0) B x y = 0 := by
      have t := scale_first xs w (fun _ _ => 0) B 0 x y
      simpa only [Rat.zero_mul] using t
    funext x y
    rw [eq,eq]
  | «section» i j =>
    funext x y
    rw [dyad_product hu b,dyad_product hv b]
  | @add P Q _ _ p q =>
    funext x y
    rw [add_first,add_first,p,q]
  | @scale r P _ p =>
    funext x y
    rw [scale_first,scale_first,p]

#print axioms dyad_product
#print axioms dyads_multiply
#print axioms generated_product_independent
end Joint

namespace Six
open Joint Col

def uneven (x : Pt) : Rat := if x.1 then 3/2 else 1/2

/-- The rule on the entire generated domain determines less than the full
rule. The actual exchange distinguishes the two measures independently. -/
theorem restricted_weight_ambiguity :
    let unit : Mass Pt := fun _ => 1
    (∀ x, 0 < uneven x ∧ 0 < unit x) ∧ uneven ≠ unit ∧
    compose uneven K K = K ∧ compose unit K K = K ∧
    (∀ A B, Generated K A → Generated K B → compose uneven A B = compose unit A B) ∧
    compose uneven ≠ compose unit ∧ (¬ ∀ x, uneven (turn x) = uneven x) ∧
    (∀ x, unit (turn x) = unit x) := by
  let unit : Mass Pt := fun _ => 1
  have ne : uneven ≠ unit := fun eq =>
    (by decide +kernel : uneven (false,a) ≠ 1) (congrFun eq (false,a))
  have alt : compose uneven K K = K := (weight_family uneven).mpr
    ⟨1/2,3/2,by decide +kernel,fun _ => ⟨rfl,rfl⟩⟩
  have base : compose unit K K = K := (compose_one K).trans reproduce
  refine ⟨?_,ne,alt,base,?_,fun eq => ne (compose_injective eq),?_,fun _ => rfl⟩
  · rintro ⟨s,i⟩
    cases s <;> cases i <;> decide +kernel
  · intro A B ha hb
    exact generated_product_independent (xs := sites) (u := uneven) (v := unit) alt base ha hb
  · exact fun h => ne ((weights_iff uneven h).mp alt)

#print axioms restricted_weight_ambiguity
end Six
end Concise.NativeIncidenceDiagram.SymmetryTest
