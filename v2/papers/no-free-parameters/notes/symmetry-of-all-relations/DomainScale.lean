import Domain
import Weights

/-!
Compare separate laws, each fixed throughout its own reproduction. Reciprocal
changes of kernel and mass preserve the generated space and give isomorphic
internal products. With the original law held fixed, the scale is rigid.
-/
set_option genInjectivity false
namespace Concise.NativeIncidenceDiagram.SymmetryTest
namespace Joint
variable {X : Type} {xs : List X} {H A : Kernel X} {w : Mass X} {c : Rat}

def times (c : Rat) (H : Kernel X) : Kernel X := fun x y => c * H x y

private theorem generated_subset (gen : Generated (times c H) A) : Generated H A := by
  induction gen with
  | zero => exact .zero
  | «section» i j =>
    have eq : dyad (times c H) i j = times (c * c) (dyad H i j) := by
      funext x y
      unfold times dyad
      grind only
    rw [eq]
    exact .scale _ (.section _ _)
  | add _ _ p q => exact .add p q
  | scale r _ p => exact .scale r p

theorem generated_times (H : Kernel X) (hc : c ≠ 0) :
    Generated (times c H) = Generated H := by
  funext A
  apply propext
  refine ⟨generated_subset,fun h => ?_⟩
  have undo : times c⁻¹ (times c H) = H := by
    funext x y
    unfold times
    rw [← Rat.mul_assoc,Rat.inv_mul_cancel c hc,Rat.one_mul]
  exact generated_subset (c := c⁻¹) (undo.symm ▸ h :
    Generated (times c⁻¹ (times c H)) A)

private theorem sum_factor (xs : List X) {f g : X → Rat} {r : Rat}
    (h : ∀ z, f z = r * g z) : (xs.map f).sum = r * (xs.map g).sum := by
  induction xs with
  | nil => exact (Rat.mul_zero _).symm
  | cons z zs ih =>
    simp only [List.map_cons,List.sum_cons,h z,ih]
    grind only

/-- Changing the mass scales the entire law, even on unscaled inputs. -/
theorem product_mass_div (xs : List X) (w : Mass X) (A B : Kernel X) (c : Rat) :
    product xs (fun x => w x / c) A B = times c⁻¹ (product xs w A B) := by
  funext x y
  unfold product times
  apply sum_factor
  intro z
  simp only [Rat.div_def]
  grind only

/-- Mapping A to cA intertwines the two compositions on every pair. -/
theorem product_times (xs : List X) (w : Mass X) (A B : Kernel X) (hc : c ≠ 0) :
    product xs (fun x => w x / c) (times c A) (times c B) =
      times c (product xs w A B) := by
  funext x y
  unfold product times
  apply sum_factor
  intro z
  have cancel : w z / c * c = w z := Rat.div_mul_cancel hc
  grind only

theorem reproduce_times (fix : product xs w H H = H) (hc : c ≠ 0) :
    product xs (fun x => w x / c) (times c H) (times c H) = times c H :=
  (product_times xs w H H hc).trans (congrArg (times c) fix)

theorem positive_div (pos : ∀ x, 0 < w x) (hc : 0 < c) :
    ∀ x, 0 < w x / c := by
  intro x
  rw [Rat.lt_div_iff hc,Rat.zero_mul]
  exact pos x

theorem generated_mass_times (m : Generated H (fun _ x => w x)) (hc : c ≠ 0) :
    Generated (times c H) (fun _ x => w x / c) := by
  rw [generated_times H hc]
  have eq : (fun _ x : X => w x / c) = (fun _ x : X => c⁻¹ * w x) := by
    funext x y
    rw [Rat.div_def,Rat.mul_comm]
  rw [eq]
  exact .scale _ m

/-- Each candidate keeps its own law and its own mass throughout.
No equality probe outside the generated domain is required here. -/
theorem scaled_domain (fix : product xs w H H = H) (hc : c ≠ 0)
    (assoc : ∀ (v : Mass X) A B D, product xs v (product xs v A B) D =
      product xs v A (product xs v B D)) :
    DomainReturn (product xs (fun x => w x / c)) (times c H) (Generated H) := by
  rw [← generated_times H hc]
  exact (domain_iff (assoc _)).mpr (reproduce_times fix hc)

/-- A fixed law cannot absorb such a change. No correction of an output
by a scalar is permitted by this statement. -/
theorem same_mass_rigid (fix : product xs w H H = H)
    (nz : ∃ x y, H x y ≠ 0) (hc : c ≠ 0)
    (ret : product xs w (times c H) (times c H) = times c H) : c = 1 := by
  obtain ⟨x,y,ne⟩ := nz
  have sq : product xs w (times c H) (times c H) x y =
      (c * c) * product xs w H H x y := by
    unfold product times
    apply sum_factor
    intro z
    grind only
  rw [ret,fix] at sq
  unfold times at sq
  grind only

#print axioms generated_times
#print axioms product_mass_div
#print axioms product_times
#print axioms reproduce_times
#print axioms positive_div
#print axioms generated_mass_times
#print axioms scaled_domain
#print axioms same_mass_rigid
end Joint

namespace Six
open Joint

/-- On the selected six sites the mass profile is admissible and the
move respects every constant mass. This entire family has the same
admissible tables and the same incidence. -/
theorem scale_family {c : Rat} (hc : 0 < c) :
    let w : Mass Pt := fun _ => 1 / c
    (∀ x, 0 < w x ∧ w (turn x) = w x) ∧
    Generated (times c K) = Generated K ∧
    DomainReturn (product sites w) (times c K) (Generated K) ∧
    Generated (times c K) (fun _ x => w x) ∧
    (∀ x y, times c K x y = 0 ↔ Q x y) := by
  have nz : c ≠ 0 := by grind only
  have fix : product sites (fun _ => 1) K K = K := (compose_one K).trans reproduce
  have adm : Generated K (fun _ _ => 1) := by
    apply (generated_iff_supported fix).mpr
    constructor <;> funext x y <;>
      rcases x with ⟨s,i⟩ <;> rcases y with ⟨t,j⟩ <;>
      cases s <;> cases i <;> cases t <;> cases j <;> decide +kernel
  refine ⟨fun x => ⟨positive_div (w := fun _ : Pt => 1)
    (fun _ => (by decide +kernel : (0 : Rat) < 1)) hc x,rfl⟩,
    generated_times K nz,scaled_domain fix nz associative,
    generated_mass_times (w := fun _ => 1) adm nz,?_⟩
  intro x y
  rw [reads]
  simp [times,Rat.mul_eq_zero,nz]

#print axioms scale_family
end Six
end Concise.NativeIncidenceDiagram.SymmetryTest
