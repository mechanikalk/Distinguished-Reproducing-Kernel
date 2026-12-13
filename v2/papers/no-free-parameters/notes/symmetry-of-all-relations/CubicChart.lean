import Drk.Papers.NoFreeParameters.CompactCubicSections

/-!
Affine evaluation on the actual kernel-generated cubic section space.
Products are compared as functions of a point in ℂ². The space need not
contain these products. The nonzero constant reading specifies the affine
chart, and remains as a factor in every reconstructed value.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.CompactCubicSections.CubicChart

abbrev Reading := sectionSpace →ₗ[ℂ] ℂ

/-- In order: 1, X, X², X³, Y, XY, X²Y, Y², XY², Y³. -/
def term (i : Fin 10) : sectionSpace :=
  coordinateEquiv (fun j => if j = i then 1 else 0)

theorem term_apply (i : Fin 10) (z : Vec) : (term i).val z = monomial i z := by
  simp [term,coordinateEquiv_apply,synthesis_apply]

theorem one_apply (z : Vec) : (term 0).val z = 1 := by
  norm_num [term_apply,monomial,firstDegree,secondDegree]

theorem first_apply (z : Vec) : (term 1).val z = z 0 := by
  norm_num [term_apply,monomial,firstDegree,secondDegree]

theorem second_apply (z : Vec) : (term 4).val z = z 1 := by
  rw [term_apply]
  change (z 0) ^ (0:ℕ) * (z 1) ^ (1:ℕ) = z 1
  simp

/-- Multiplication in this definition is ordinary scalar multiplication
of values at a point. There is no product operation on sectionSpace. -/
def RespectsProducts (L : Reading) :=
  ∀ f g h k : sectionSpace, (∀ z : Vec, f.val z * g.val z = h.val z * k.val z) →
    L f * L g = L h * L k

def step (L : Reading) (i j k : Fin 10) :=
  L (term i) * L (term j) = L (term k) * L (term 0)

/-- Only factorizations with total degree at most three are needed. -/
def Seven (L : Reading) :=
  step L 1 1 2 ∧ step L 2 1 3 ∧ step L 1 4 5 ∧ step L 2 4 6 ∧
  step L 4 4 7 ∧ step L 1 7 8 ∧ step L 7 4 9

def point (L : Reading) : Vec :=
  ![L (term 1) / L (term 0), L (term 4) / L (term 0)]

def ReadsAt (L : Reading) (z : Vec) :=
  ∀ f : sectionSpace, L f = L (term 0) * f.val z

variable {L : Reading}

private theorem factors (i j k : Fin 10)
    (a : firstDegree i + firstDegree j = firstDegree k)
    (b : secondDegree i + secondDegree j = secondDegree k) (z : Vec) :
    (term i).val z * (term j).val z = (term k).val z := by
  simp only [term_apply,monomial,← a,← b,pow_add]
  ring

theorem seven_of_products (h : RespectsProducts L) : Seven L := by
  unfold Seven step
  refine ⟨h _ _ _ _ ?_,h _ _ _ _ ?_,h _ _ _ _ ?_,h _ _ _ _ ?_,
    h _ _ _ _ ?_,h _ _ _ _ ?_,h _ _ _ _ ?_⟩
  all_goals
    intro z
    rw [one_apply,mul_one]
    exact factors _ _ _ (by decide) (by decide) z

private theorem from_step (nz : L (term 0) ≠ 0) {i j k : Fin 10}
    (s : step L i j k) (factor : ∀ z, (term i).val z * (term j).val z = (term k).val z)
    (hi : L (term i) = L (term 0) * (term i).val (point L))
    (hj : L (term j) = L (term 0) * (term j).val (point L)) :
    L (term k) = L (term 0) * (term k).val (point L) := by
  apply mul_right_cancel₀ nz
  unfold step at s
  rw [← s,hi,hj,← factor (point L)]
  ring

theorem term_values (nz : L (term 0) ≠ 0) (s : Seven L) (i : Fin 10) :
    L (term i) = L (term 0) * (term i).val (point L) := by
  have f : L (term 1) = L (term 0) * (term 1).val (point L) := by
    rw [first_apply]
    change _ = L (term 0) * (L (term 1) / L (term 0))
    field_simp
  have g : L (term 4) = L (term 0) * (term 4).val (point L) := by
    rw [second_apply]
    change _ = L (term 0) * (L (term 4) / L (term 0))
    field_simp
  obtain ⟨s2,s3,s5,s6,s7,s8,s9⟩ := s
  have h2 := from_step nz s2 (factors _ _ _ (by decide) (by decide)) f f
  have h7 := from_step nz s7 (factors _ _ _ (by decide) (by decide)) g g
  fin_cases i
  · simp [one_apply]
  · exact f
  · exact h2
  · exact from_step nz s3 (factors _ _ _ (by decide) (by decide)) h2 f
  · exact g
  · exact from_step nz s5 (factors _ _ _ (by decide) (by decide)) f g
  · exact from_step nz s6 (factors _ _ _ (by decide) (by decide)) h2 g
  · exact h7
  · exact from_step nz s8 (factors _ _ _ (by decide) (by decide)) f h7
  · exact from_step nz s9 (factors _ _ _ (by decide) (by decide)) h7 g

theorem reading_of_seven (nz : L (term 0) ≠ 0) (s : Seven L) : ReadsAt L (point L) := by
  intro f
  obtain ⟨c,rfl⟩ := coordinateEquiv.surjective f
  have expand : coordinateEquiv c = ∑ i, c i • term i := by
    unfold term
    simp only [← map_smul,← map_sum]
    apply congrArg coordinateEquiv
    funext j
    simp [Finset.sum_apply]
  rw [coordinateEquiv_apply,synthesis_apply,expand,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,term_values nz s i,term_apply,smul_eq_mul]
  ring

theorem point_unique (nz : L (term 0) ≠ 0) {z : Vec} (h : ReadsAt L z) :
    z = point L := by
  have a := h (term 1)
  have b := h (term 4)
  rw [first_apply] at a
  rw [second_apply] at b
  funext j
  fin_cases j
  · change z 0 = L (term 1) / L (term 0)
    rw [a]
    field_simp
  · change z 1 = L (term 4) / L (term 0)
    rw [b]
    field_simp

theorem products_of_reading {z : Vec} (h : ReadsAt L z) : RespectsProducts L := by
  intro f g a b eq
  rw [h f,h g,h a,h b]
  calc
    _ = L (term 0) ^ 2 * (f.val z * g.val z) := by ring
    _ = _ := by rw [eq z]; ring

theorem products_iff_seven (nz : L (term 0) ≠ 0) : RespectsProducts L ↔ Seven L :=
  ⟨seven_of_products,fun h => products_of_reading (reading_of_seven nz h)⟩

theorem affine_characterization (nz : L (term 0) ≠ 0) :
    RespectsProducts L ↔ ∃! z : Vec, ReadsAt L z := by
  constructor
  · intro h
    exact ⟨point L,reading_of_seven nz (seven_of_products h),fun _ hz => point_unique nz hz⟩
  · rintro ⟨z,hz,_⟩
    exact products_of_reading hz

/-- Evaluation scaled by a, with no change to the linear functional's value. -/
def scaledEval (a : ℂ) (z : Vec) : Reading :=
  a • ((LinearMap.proj z).comp sectionSpace.subtype)

theorem scaledEval_at (a : ℂ) (z : Vec) : ReadsAt (scaledEval a z) z := by
  intro f
  change a * f.val z = a * (term 0).val z * f.val z
  rw [one_apply,mul_one]

theorem scaledEval_recovers {a : ℂ} (ha : a ≠ 0) (z : Vec) :
    RespectsProducts (scaledEval a z) ∧ point (scaledEval a z) = z := by
  have nz : scaledEval a z (term 0) ≠ 0 := by
    change a * (term 0).val z ≠ 0
    rwa [one_apply,mul_one]
  exact ⟨products_of_reading (scaledEval_at _ _),
    (point_unique nz (scaledEval_at _ _)).symm⟩

theorem scaledEval_eq (nz : L (term 0) ≠ 0) (s : Seven L) :
    L = scaledEval (L (term 0)) (point L) :=
  LinearMap.ext (reading_of_seven nz s)

open KernelJetCarrier

/-- Use precisely the compact kernel section in the imported theorem. -/
def cubic (w : Vec) : sectionSpace :=
  ⟨kernelSection true 3 w,kernelCoefficients w,(kernelSection_eq_synthesis w).symm⟩

theorem section_reading (nz : L (term 0) ≠ 0) (s : Seven L) (w : Vec) :
    L (cubic w) = L (term 0) * (1 + overlap (point L) w) ^ 3 :=
  reading_of_seven nz s (cubic w)

theorem section_zero (nz : L (term 0) ≠ 0) (s : Seven L) (w : Vec) :
    L (cubic w) = 0 ↔ overlap (point L) w = -1 := by
  rw [section_reading nz s w]
  rw [mul_eq_zero, or_iff_right nz, pow_eq_zero_iff (by decide : (3 : ℕ) ≠ 0),
    add_eq_zero_iff_neg_eq, eq_comm]

#print axioms scaledEval_at
#print axioms scaledEval_recovers
#print axioms scaledEval_eq
#print axioms section_reading
#print axioms section_zero
#print axioms term_apply
#print axioms seven_of_products
#print axioms term_values
#print axioms reading_of_seven
#print axioms point_unique
#print axioms products_of_reading
#print axioms products_iff_seven
#print axioms affine_characterization
end Drk.FPL.CompactCubicSections.CubicChart
