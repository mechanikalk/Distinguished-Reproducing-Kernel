import RHLockRange

set_option autoImplicit false
set_option genInjectivity false

noncomputable section
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.Lock

variable {K : Type} (R : Ops K)
local infix:50 " ≋ " => R.same
local infixl:65 " ⊕ₗ " => R.add
local infixl:65 " ⊖ₗ " => R.sub
local infixl:70 " ⊗ₗ " => R.mul

variable (H : TripleIndex → TripleIndex → K) (G : PairIndex → PairIndex → K)
variable {U U' : TripleIndex → TripleIndex → K} {V V' : PairIndex → PairIndex → K}
variable {x y z : K}

theorem root_product (a : root R x) (b : root R y) : root R (x ⊗ₗ y) :=
  ⟨phase_product R a.1 b.1,R.trans (sixth_mul R x y)
    (R.trans (R.mc a.2 b.2) (R.mu _))⟩

theorem central_product {ι : Type} (s : Coordinates R ι)
    {A B : ι → ι → K} {a b c : K} (h : equal R A (scale R (R.bar a) s.eye))
    (g : equal R B (scale R (R.bar b) s.eye)) (k : c ≋ a ⊗ₗ b) :
    equal R (prod R s A B) (scale R (R.bar c) s.eye) := by
  intro i j
  have eq := s.respect (fun t => R.mc (h i t) (g t j))
  have l := prod_scaled R s (R.bar a) (R.bar b) s.eye s.eye i j
  have d := R.symm (R.trans (R.bc k) (R.bmul _ _))
  exact R.trans eq (R.trans l (R.mc d (s.pick i (fun t => s.eye t j))))

/-- Multiplication in the identity fibre corresponds to multiplication
    of the norm-one sixth roots. -/
theorem kernel_product (a : fibre R H G U V x) (b : fibre R H G U' V' y) :
    fibre R H G (prod R (space R) U U') (prod R (plane R) V V') (x ⊗ₗ y) := by
  obtain ⟨p,l,r⟩ := (kernel_iff R H G).mp a
  obtain ⟨q,l',r'⟩ := (kernel_iff R H G).mp b
  exact (kernel_iff R H G).mpr ⟨root_product R p q,
    central_product R (space R) l l' (square_mul R x y),
    central_product R (plane R) r r' (cube_mul R x y)⟩

/-- The complete calculation for arbitrary Gram matrices, including
    the exact image criterion and the ambiguity over each image point. -/
def map_laws :=
  (equal R (phi R (eye3 R) (eye2 R) R.one).1 (eye3 R) ∧
   equal R (phi R (eye3 R) (eye2 R) R.one).2 (eye2 R)) ∧
  (∀ U V z, source R H G U V z →
    locked R H G (phi R U V z) ∧
    (det3 R (phi R U V z).1 ≋ sixth R z) ∧ (det2 R (phi R U V z).2 ≋ sixth R z)) ∧
  (∀ U U' V V' x y,
    let F := phi R U V x
    let E := phi R U' V' y
    let W := phi R (prod R (space R) U U') (prod R (plane R) V V') (x ⊗ₗ y)
    equal R (prod R (space R) F.1 E.1) W.1 ∧ equal R (prod R (plane R) F.2 E.2) W.2) ∧
  (∀ U V z, fibre R H G U V z ↔ root R z ∧
      equal R U (scale R (R.bar (square R z)) (eye3 R)) ∧
      equal R V (scale R (R.bar (cube R z)) (eye2 R))) ∧
  (∀ z, (∃ U V, fibre R H G U V z) ↔ root R z) ∧
  (∀ U V U' V' z, fibre R H G U V z → fibre R H G U' V' z →
    equal R U U' ∧ equal R V V') ∧
  (∀ U V U' V' x y, fibre R H G U V x → fibre R H G U' V' y →
    fibre R H G (prod R (space R) U U') (prod R (plane R) V V') (x ⊗ₗ y)) ∧
  (∀ U V U' V' x y, source R H G U V x → source R H G U' V' y →
    ((equal R (phi R U V x).1 (phi R U' V' y).1 ∧ equal R (phi R U V x).2 (phi R U' V' y).2) ↔
      ∃ t, root R t ∧ (y ⊗ₗ t ≋ x) ∧ equal R U' (scale R (square R t) U) ∧
        equal R V' (scale R (cube R t) V) ∧ ∀ s, y ⊗ₗ s ≋ x → s ≋ t)) ∧
  ∀ U V, (∃ A B z, source R H G A B z ∧ equal R (phi R A B z).1 U ∧ equal R (phi R A B z).2 V) ↔
      locked R H G (U,V) ∧ ∃ z, phase R z ∧ (sixth R z ≋ det3 R U)

theorem determinant_lock : map_laws R H G :=
  ⟨phi_identity R,fun _ _ _ => image R H G,phi_product R,fun _ _ _ => kernel_iff R H G,
    fun _ => kernel_parameters R H G,fun _ _ _ _ _ => kernel_unique R H G,
    fun _ _ _ _ _ _ => kernel_product R H G,fun _ _ _ _ _ _ => same_image R H G,
    fun _ _ => range_iff R H G⟩

#print axioms root_product
#print axioms central_product
#print axioms kernel_product
#print axioms map_laws
#print axioms determinant_lock
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.Lock
