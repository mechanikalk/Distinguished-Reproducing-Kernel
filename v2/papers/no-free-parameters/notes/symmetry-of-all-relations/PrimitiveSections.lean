import DomainWeights

/-!
A section gives a rank-one corner of the generated domain. Its scalar is
forced by exact nonzero idempotence. Even the compression of an arbitrary
generated table depends on just one entry of that table.
-/
set_option genInjectivity false
namespace Concise.NativeIncidenceDiagram.SymmetryTest.Joint
variable {X : Type} {xs : List X} {w : Mass X} {H B : Kernel X} {i j : X}

def sectionPoint (H : Kernel X) (i : X) : Kernel X :=
  fun x y => (H i i)⁻¹ * dyad H i i x y

theorem sectionPoint_generated (H : Kernel X) (i : X) : Generated H (sectionPoint H i) :=
  .scale _ (.section i i)

theorem sectionPoint_diagonal (hi : H i i ≠ 0) : sectionPoint H i i i = H i i := by
  unfold sectionPoint dyad
  rw [← Rat.mul_assoc,Rat.inv_mul_cancel _ hi,Rat.one_mul]

theorem sectionPoint_nonzero (hi : H i i ≠ 0) : sectionPoint H i ≠ (fun _ _ => 0) :=
  fun eq => hi ((sectionPoint_diagonal hi).symm.trans (congrFun (congrFun eq i) i))

theorem sectionPoint_symmetric (sym : ∀ x y, H x y = H y x) (i x y : X) :
    sectionPoint H i x y = sectionPoint H i y x := by
  unfold sectionPoint dyad
  rw [sym x i,sym i y,Rat.mul_comm (H i x)]

private theorem section_sum_scale (xs : List X) {f g : X → Rat} {r : Rat}
    (h : ∀ z, f z = r * g z) : (xs.map f).sum = r * (xs.map g).sum := by
  induction xs with
  | nil => exact (Rat.mul_zero _).symm
  | cons z zs ih =>
    simp only [List.map_cons,List.sum_cons,h z,ih]
    grind only

theorem scaled_dyad_left (fix : product xs w H H = H) (b : Generated H B)
    (r : Rat) (i j x y : X) :
    product xs w (fun u v => r * dyad H i j u v) B x y = r * H x i * B j y := by
  calc
    _ = r * product xs w (dyad H i j) B x y := by
      unfold product
      apply section_sum_scale
      intro z
      grind only
    _ = _ := by rw [dyad_product fix b,Rat.mul_assoc]

/-- The coefficient of every nonzero idempotent on the ray of a diagonal
dyad is uniquely determined by the original comparison. -/
theorem dyad_scale_forced (fix : product xs w H H = H)
    (hi : H i i ≠ 0) (r : Rat) (hr : r ≠ 0)
    (idem : let P := fun x y => r * dyad H i i x y
            product xs w P P = P) : r = (H i i)⁻¹ := by
  have eq := congrFun (congrFun idem i) i
  rw [scaled_dyad_left fix (.scale r (.section i i))] at eq
  unfold dyad at eq
  have unit : H i i * r = 1 := by grind only
  exact (Rat.inv_eq_of_mul_eq_one unit).symm

theorem sectionPoint_left (fix : product xs w H H = H) (b : Generated H B) (i x y : X) :
    product xs w (sectionPoint H i) B x y = (H i i)⁻¹ * H x i * B i y :=
  scaled_dyad_left fix b _ _ _ _ _

theorem sectionPoint_idempotent (fix : product xs w H H = H) (hi : H i i ≠ 0) :
    product xs w (sectionPoint H i) (sectionPoint H i) = sectionPoint H i := by
  funext x y
  rw [sectionPoint_left fix (sectionPoint_generated H i)]
  unfold sectionPoint dyad
  rw [← Rat.mul_assoc (H i i)⁻¹ (H i i),Rat.inv_mul_cancel _ hi,Rat.one_mul,Rat.mul_assoc]

/-- Reading the product at its two sites recovers their comparison. -/
theorem sectionPoint_cross (fix : product xs w H H = H)
    (hi : H i i ≠ 0) (hj : H j j ≠ 0) :
    product xs w (sectionPoint H i) (sectionPoint H j) i j = H i j := by
  rw [sectionPoint_left fix (sectionPoint_generated H j),Rat.inv_mul_cancel _ hi,Rat.one_mul]
  unfold sectionPoint dyad
  rw [Rat.mul_comm (H i j),← Rat.mul_assoc,Rat.inv_mul_cancel _ hj,Rat.one_mul]

theorem sectionPoint_orthogonal (fix : product xs w H H = H)
    (hi : H i i ≠ 0) (hj : H j j ≠ 0) :
    product xs w (sectionPoint H i) (sectionPoint H j) = (fun _ _ => 0) ↔ H i j = 0 := by
  constructor
  · intro eq
    exact (sectionPoint_cross fix hi hj).symm.trans (congrFun (congrFun eq i) j)
  · intro h
    funext x y
    rw [sectionPoint_left fix (sectionPoint_generated H j)]
    simp [sectionPoint,dyad,h]

/-- Compressing by a scaled dyad extracts one entry of the input. -/
theorem scaled_dyad_compression (fix : product xs w H H = H) (b : Generated H B)
    (r : Rat) (i j : X) :
    let p := fun x y => r * dyad H j i x y
    product xs w (product xs w p B) p = fun x y => (r * B i j) * p x y := by
  dsimp only
  funext x y
  calc
    _ = (r * r * H x j * H i y) * product xs w B H i j := by
      change (xs.map (fun z => product xs w (fun u v => r * dyad H j i u v) B x z * w z *
        (r * dyad H j i z y))).sum = _
      apply section_sum_scale
      intro z
      rw [scaled_dyad_left fix b]
      unfold dyad
      grind only
    _ = _ := by
      rw [(b.supported_by fix).2]
      unfold dyad
      grind only

/-- Any nonzero entry yields a nonzero idempotent with a scalar corner,
without a symmetry assumption. -/
theorem offdiag (fix : product xs w H H = H) (h : H i j ≠ 0) :
    ∃ p, Generated H p ∧ p ≠ (fun _ _ => 0) ∧ product xs w p p = p ∧
      ∀ B, Generated H B → ∃ r : Rat, product xs w (product xs w p B) p =
        fun x y => r * p x y := by
  let p := fun x y => (H i j)⁻¹ * dyad H j i x y
  have gen : Generated H p := .scale _ (.section j i)
  refine ⟨p,gen,?_,?_,fun B b => ⟨_,scaled_dyad_compression fix b _ i j⟩⟩
  · intro zero
    have e : p i j = H i j := by
      unfold p dyad
      rw [← Rat.mul_assoc,Rat.inv_mul_cancel _ h,Rat.one_mul]
    exact h (e.symm.trans (congrFun (congrFun zero i) j))
  · funext x y
    unfold p
    rw [scaled_dyad_left fix gen]
    unfold p dyad
    rw [← Rat.mul_assoc (H i j)⁻¹ (H i j),Rat.inv_mul_cancel _ h,Rat.one_mul,Rat.mul_assoc]

theorem sectionPoint_compression_eq (fix : product xs w H H = H) (b : Generated H B) (i : X) :
    product xs w (product xs w (sectionPoint H i) B) (sectionPoint H i) =
      fun x y => ((H i i)⁻¹ * B i i) * sectionPoint H i x y :=
  scaled_dyad_compression fix b _ i i

theorem sectionPoint_compression (fix : product xs w H H = H) (hi : H i i ≠ 0)
    (b : Generated H B) :
    ∃ r : Rat, product xs w (product xs w (sectionPoint H i) B) (sectionPoint H i) =
      fun x y => r * sectionPoint H i x y := by
  refine ⟨(sectionPoint H i i i)⁻¹ * B i i,?_⟩
  rw [sectionPoint_diagonal hi]
  exact sectionPoint_compression_eq fix b i

#print axioms sectionPoint_generated
#print axioms sectionPoint_diagonal
#print axioms sectionPoint_nonzero
#print axioms sectionPoint_symmetric
#print axioms scaled_dyad_left
#print axioms dyad_scale_forced
#print axioms sectionPoint_left
#print axioms sectionPoint_idempotent
#print axioms sectionPoint_cross
#print axioms sectionPoint_orthogonal
#print axioms scaled_dyad_compression
#print axioms offdiag
#print axioms sectionPoint_compression_eq
#print axioms sectionPoint_compression
end Concise.NativeIncidenceDiagram.SymmetryTest.Joint
