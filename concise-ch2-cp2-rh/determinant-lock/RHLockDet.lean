import RHLockBase

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.Lock

variable {K : Type} (R : Ops K)
local infix:50 " ≋ " => R.same
local infixl:65 " ⊕ₗ " => R.add
local infixl:65 " ⊖ₗ " => R.sub
local infixl:70 " ⊗ₗ " => R.mul

def minor (a b c d : K) := a ⊗ₗ d ⊖ₗ b ⊗ₗ c

def det2 (A : PairIndex → PairIndex → K) :=
  minor R (A .i .i) (A .i .j) (A .j .i) (A .j .j)

/-- Laplace expansion along the first row. -/
def det3 (A : TripleIndex → TripleIndex → K) :=
  A .i .i ⊗ₗ minor R (A .j .j) (A .j .k) (A .k .j) (A .k .k) ⊖ₗ
  A .i .j ⊗ₗ minor R (A .j .i) (A .j .k) (A .k .i) (A .k .k) ⊕ₗ
  A .i .k ⊗ₗ minor R (A .j .i) (A .j .j) (A .k .i) (A .k .j)

theorem minor_equal {a b c d e f g h : K}
    (ae : a ≋ e) (bf : b ≋ f) (cg : c ≋ g) (dh : d ≋ h) :
    minor R a b c d ≋ minor R e f g h :=
  R.sc (R.mc ae dh) (R.mc bf cg)

theorem det2_equal {A B : PairIndex → PairIndex → K} (h : equal R A B) :
    det2 R A ≋ det2 R B :=
  minor_equal R (h .i .i) (h .i .j) (h .j .i) (h .j .j)

theorem det3_equal {A B : TripleIndex → TripleIndex → K} (h : equal R A B) :
    det3 R A ≋ det3 R B :=
  R.ac (R.sc
    (R.mc (h .i .i) (minor_equal R (h .j .j) (h .j .k) (h .k .j) (h .k .k)))
    (R.mc (h .i .j) (minor_equal R (h .j .i) (h .j .k) (h .k .i) (h .k .k))))
    (R.mc (h .i .k) (minor_equal R (h .j .i) (h .j .j) (h .k .i) (h .k .j)))

theorem det2_one : det2 R (eye2 R) ≋ R.one :=
  R.trans (R.sc (R.mu R.one) (R.mz R.zero)) (R.sz R.one)

theorem det3_one : det3 R (eye3 R) ≋ R.one := by
  have head := R.trans (R.mu (det2 R (eye2 R))) (det2_one R)
  have next := R.mz (minor R R.zero R.zero R.zero R.one)
  have last := R.mz (minor R R.zero R.one R.zero R.zero)
  exact R.trans (R.ac (R.sc head next) last) (R.trans (R.za _) (R.sz R.one))

theorem minor_scale (z a b c d : K) :
    minor R (z ⊗ₗ a) (z ⊗ₗ b) (z ⊗ₗ c) (z ⊗ₗ d) ≋
      square R z ⊗ₗ minor R a b c d :=
  R.trans (R.sc (medial R z a z d) (medial R z b z c))
    (R.symm (R.diff (square R z) (a ⊗ₗ d) (b ⊗ₗ c)))

theorem det2_scale (z : K) (A : PairIndex → PairIndex → K) :
    det2 R (scale R z A) ≋ square R z ⊗ₗ det2 R A :=
  minor_scale R z (A .i .i) (A .i .j) (A .j .i) (A .j .j)

theorem cofactor_scale (z x a b c d : K) :
    (z ⊗ₗ x) ⊗ₗ minor R (z ⊗ₗ a) (z ⊗ₗ b) (z ⊗ₗ c) (z ⊗ₗ d) ≋
      cube R z ⊗ₗ (x ⊗ₗ minor R a b c d) :=
  R.trans (R.mc (R.refl (z ⊗ₗ x)) (minor_scale R z a b c d))
    (medial R z x (square R z) (minor R a b c d))

theorem det3_scale (z : K) (A : TripleIndex → TripleIndex → K) :
    det3 R (scale R z A) ≋ cube R z ⊗ₗ det3 R A := by
  have a := cofactor_scale R z (A .i .i) (A .j .j) (A .j .k) (A .k .j) (A .k .k)
  have b := cofactor_scale R z (A .i .j) (A .j .i) (A .j .k) (A .k .i) (A .k .k)
  have c := cofactor_scale R z (A .i .k) (A .j .i) (A .j .j) (A .k .i) (A .k .j)
  have first := R.trans (R.sc a b) (R.symm (R.diff (cube R z) _ _))
  exact R.trans (R.ac first c) (R.symm (R.dist (cube R z) _ _))

#print axioms minor
#print axioms det2
#print axioms det3
#print axioms minor_equal
#print axioms det2_equal
#print axioms det3_equal
#print axioms det2_one
#print axioms det3_one
#print axioms minor_scale
#print axioms det2_scale
#print axioms cofactor_scale
#print axioms det3_scale

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.Lock
