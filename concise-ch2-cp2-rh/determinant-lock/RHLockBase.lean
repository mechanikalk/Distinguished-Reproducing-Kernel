import RHLockOps

set_option autoImplicit false
set_option genInjectivity false

noncomputable section
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.Lock

variable {K : Type} (R : Ops K)
local infix:50 " ≋ " => R.same
local infixl:65 " ⊕ₗ " => R.add
local infixl:65 " ⊖ₗ " => R.sub
local infixl:70 " ⊗ₗ " => R.mul

inductive PairIndex where
  | i | j

inductive TripleIndex where
  | i | j | k

def eye2 : PairIndex → PairIndex → K :=
  PairIndex.rec (motive:=fun _ => PairIndex → K)
    (PairIndex.rec (motive:=fun _ => K) R.one R.zero)
    (PairIndex.rec (motive:=fun _ => K) R.zero R.one)

def eye3 : TripleIndex → TripleIndex → K :=
  TripleIndex.rec (motive:=fun _ => TripleIndex → K)
    (TripleIndex.rec (motive:=fun _ => K) R.one R.zero R.zero)
    (TripleIndex.rec (motive:=fun _ => K) R.zero R.one R.zero)
    (TripleIndex.rec (motive:=fun _ => K) R.zero R.zero R.one)

variable {ι : Type}

def equal (A B : ι → ι → K) := ∀ i j, A i j ≋ B i j

def scale (z : K) (A : ι → ι → K) (i j : ι) := z ⊗ₗ A i j

theorem um (a : K) : a ⊗ₗ R.one ≋ a := R.trans (R.comm _ _) (R.mu a)
theorem zm (a : K) : a ⊗ₗ R.zero ≋ R.zero := R.trans (R.comm _ _) (R.mz a)
theorem exchange (x y z : K) : x ⊗ₗ (y ⊗ₗ z) ≋ y ⊗ₗ (x ⊗ₗ z) :=
  R.trans (R.symm (R.ma _ _ _)) (R.trans (R.mc (R.comm _ _) (R.refl _)) (R.ma _ _ _))

theorem medial (a b c d : K) : (a ⊗ₗ b) ⊗ₗ (c ⊗ₗ d) ≋ (a ⊗ₗ c) ⊗ₗ (b ⊗ₗ d) :=
  R.trans (R.ma _ _ _) (R.trans (R.mc (R.refl _) (exchange R b c d)) (R.symm (R.ma _ _ _)))

theorem square_mul (x y : K) : square R (x ⊗ₗ y) ≋ square R x ⊗ₗ square R y :=
  medial R x y x y

theorem cube_mul (x y : K) : cube R (x ⊗ₗ y) ≋ cube R x ⊗ₗ cube R y :=
  R.trans (R.mc (R.refl (x ⊗ₗ y)) (square_mul R x y)) (medial R x y _ _)

theorem cube_square (x : K) : cube R (square R x) ≋ sixth R x := cube_mul R x x

theorem equal_scale (x : K) {A B : ι → ι → K} (h : equal R A B) :
    equal R (scale R x A) (scale R x B) :=
  fun i j => R.mc (R.refl x) (h i j)

#print axioms PairIndex
#print axioms TripleIndex
#print axioms eye2
#print axioms eye3
#print axioms equal
#print axioms scale
#print axioms um
#print axioms zm
#print axioms exchange
#print axioms medial
#print axioms square_mul
#print axioms cube_mul
#print axioms cube_square
#print axioms equal_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.Lock
