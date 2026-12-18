import RHLockBase

set_option autoImplicit false
set_option genInjectivity false

noncomputable section
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.Lock

variable {K : Type} (R : Ops K)
local infix:50 " ≋ " => R.same
local infixl:65 " ⊕ₗ " => R.add
local infixl:65 " ⊖ₗ " => R.sub
local infixl:70 " ⊗ₗ " => R.mul

variable {ι : Type}

/-- Finite coordinate summation. We construct both required dimensions. -/
structure Coordinates (R : Ops K) (ι : Type) where
  sum : (ι → K) → K
  eye : ι → ι → K
  respect : ∀ {v u : ι → K}, (∀ i, R.same (v i) (u i)) → R.same (sum v) (sum u)
  factor : ∀ c (v : ι → K), R.same (sum (fun i => R.mul c (v i))) (R.mul c (sum v))
  pick : ∀ i (v : ι → K), R.same (sum (fun j => R.mul (eye i j) (v j))) (v i)

def plane : Coordinates R PairIndex where
  sum v := v .i ⊕ₗ v .j
  eye := eye2 R
  respect h := R.ac (h .i) (h .j)
  factor x v := R.symm (R.dist x (v .i) (v .j))
  pick := by
    intro idx v
    cases idx with
    | i => exact R.trans (R.ac (R.mu _) (R.mz _)) (R.za _)
    | j => exact R.trans (R.ac (R.mz _) (R.mu _)) (R.az _)

def space : Coordinates R TripleIndex where
  sum v := v .i ⊕ₗ (v .j ⊕ₗ v .k)
  eye := eye3 R
  respect h := R.ac (h .i) (R.ac (h .j) (h .k))
  factor x v := R.symm (R.trans (R.dist _ _ _) (R.ac (R.refl _) (R.dist _ _ _)))
  pick := by
    intro idx v
    cases idx with
    | i =>
      exact R.trans (R.ac (R.mu _) (R.trans (R.ac (R.mz _) (R.mz _)) (R.az _))) (R.za _)
    | j =>
      exact R.trans (R.ac (R.mz _) (R.trans (R.ac (R.mu _) (R.mz _)) (R.za _))) (R.az _)
    | k =>
      exact R.trans (R.ac (R.mz _) (R.trans (R.ac (R.mz _) (R.mu _)) (R.az _))) (R.az _)

variable (s : Coordinates R ι)

def act (A : ι → ι → K) (x : ι → K) (i : ι) := s.sum (fun j => A i j ⊗ₗ x j)
def prod (A B : ι → ι → K) (i j : ι) := act R s A (fun k => B k j) i

/-- The Gram matrix need not be diagonal. -/
def pairing (H : ι → ι → K) (x y : ι → K) :=
  s.sum (fun i => s.sum (fun j => (R.bar (x i) ⊗ₗ y j) ⊗ₗ H i j))

def preserves (H A : ι → ι → K) :=
  ∀ x y, pairing R s H (act R s A x) (act R s A y) ≋ pairing R s H x y

theorem bar_phase {z : K} (h : phase R z) : phase R (R.bar z) :=
  R.trans (R.mc (R.refl _) (R.invol z)) (R.trans (R.comm _ _) h)

theorem phase_product {x y : K} (p : phase R x) (q : phase R y) : phase R (x ⊗ₗ y) :=
  R.trans (R.mc (R.refl _) (R.bmul x y))
    (R.trans (medial R _ _ _ _) (R.trans (R.mc p q) (R.mu _)))

theorem square_phase {z : K} (h : phase R z) : phase R (square R z) := phase_product R h h
theorem cube_phase {z : K} (h : phase R z) : phase R (cube R z) :=
  phase_product R h (square_phase R h)

theorem act_scaled (z : K) (A : ι → ι → K) (x : ι → K) (i : ι) :
    act R s (scale R z A) x i ≋ z ⊗ₗ act R s A x i :=
  R.trans (s.respect (fun j => R.ma z (A i j) (x j))) (s.factor z _)

theorem prod_scaled (a b : K) (A B : ι → ι → K) :
    equal R (prod R s (scale R a A) (scale R b B)) (scale R (a ⊗ₗ b) (prod R s A B)) :=
  fun i j => R.trans (s.respect (fun k => medial R a (A i k) b (B k j))) (s.factor _ _)

theorem pairing_same (H : ι → ι → K) {x y a b : ι → K}
    (h : ∀ i, x i ≋ a i) (g : ∀ j, y j ≋ b j) :
    pairing R s H x y ≋ pairing R s H a b :=
  s.respect (fun i => s.respect (fun j => R.mc (R.mc (R.bc (h i)) (g j)) (R.refl (H i j))))

theorem pairing_scaled (H : ι → ι → K) {z : K} (p : phase R z) (x y : ι → K) :
    pairing R s H (fun i => z ⊗ₗ x i) (fun i => z ⊗ₗ y i) ≋ pairing R s H x y := by
  have h (i j : ι) :
      R.bar (z ⊗ₗ x i) ⊗ₗ (z ⊗ₗ y j) ≋ R.bar (x i) ⊗ₗ y j :=
    R.trans (R.mc (R.bmul z (x i)) (R.refl _))
      (R.trans (medial R _ _ _ _)
        (R.trans (R.mc (R.trans (R.comm _ _) p) (R.refl _)) (R.mu _)))
  exact s.respect (fun i => s.respect (fun j => R.mc (h i j) (R.refl (H i j))))

theorem eye_preserves (H : ι → ι → K) : preserves R s H s.eye :=
  fun x y => pairing_same R s H (fun i => s.pick i x) (fun i => s.pick i y)

theorem scale_preserves {H A : ι → ι → K} {z : K} (p : phase R z)
    (h : preserves R s H A) : preserves R s H (scale R z A) :=
  fun x y => R.trans (pairing_same R s H (act_scaled R s z A x) (act_scaled R s z A y))
    (R.trans (pairing_scaled R s H p _ _) (h x y))

theorem preserves_equal {H A B : ι → ι → K} (e : equal R A B) (h : preserves R s H B) :
    preserves R s H A := by
  have q (x : ι → K) (i : ι) : act R s A x i ≋ act R s B x i :=
    s.respect (fun j => R.mc (e i j) (R.refl (x j)))
  exact fun x y => R.trans (pairing_same R s H (q x) (q y)) (h x y)

#print axioms Coordinates
#print axioms plane
#print axioms space
#print axioms act
#print axioms prod
#print axioms pairing
#print axioms preserves
#print axioms bar_phase
#print axioms phase_product
#print axioms square_phase
#print axioms cube_phase
#print axioms act_scaled
#print axioms prod_scaled
#print axioms pairing_same
#print axioms pairing_scaled
#print axioms eye_preserves
#print axioms scale_preserves
#print axioms preserves_equal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.Lock
