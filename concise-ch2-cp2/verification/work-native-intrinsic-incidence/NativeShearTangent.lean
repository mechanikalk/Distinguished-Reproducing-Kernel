import NativePlaneLanguage

/-! Exact finite differences of a projective map. Clearing the two
denominators determines an additive tangent even on increments whose
endpoint would be a pole. No limit or differentiability is assumed. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 2000000
namespace Concise.NativeShear
open NativeCompletedScalarAlgebra NativeSelection

def add (x z : Vec 2) : Vec 2 := fun i => x i+z i
def sub (x z : Vec 2) : Vec 2 := fun i => x i-z i

def base (x y : Vec 2) : Scalar := 1+overlap x y
def proj (x y : Vec 2) : Vec 2 := smul (base x y)⁻¹ x

def tangent (x y z : Vec 2) : Vec 2 :=
  fun i => (base x y*z i-x i*overlap z y)/(base x y)^2

def invTangent (x y z : Vec 2) : Vec 2 :=
  fun i => base x y*(z i+x i*overlap z y)

theorem overlap_add (x z y : Vec 2) : overlap (add x z) y=overlap x y+overlap z y := by
  rw [overlap_two,overlap_two,overlap_two]
  unfold add
  grind only

theorem base_add (x y z : Vec 2) : base (add x z) y=base x y+overlap z y := by
  unfold base
  rw [overlap_add]
  grind only

theorem tangent_apply (x y z : Vec 2) (i : Fin 2) :
    tangent x y z i=(base x y*z i-x i*overlap z y)*(base x y)⁻¹*(base x y)⁻¹ := by
  rw [tangent,Lean.Grind.Field.div_eq_mul_inv,Lean.Grind.Semiring.pow_two,Lean.Grind.Field.inv_mul]
  grind only

theorem tangent_add (x y z w : Vec 2) :
    tangent x y (add z w)=add (tangent x y z) (tangent x y w) := by
  funext i
  rw [add,tangent_apply,tangent_apply,tangent_apply,overlap_add,add]
  grind only

theorem tangent_smul (x y : Vec 2) (a : Scalar) (z : Vec 2) :
    tangent x y (smul a z)=smul a (tangent x y z) := by
  funext i
  rw [smul,tangent_apply,tangent_apply,overlap_smul_left,smul]
  grind only

theorem invTangent_add (x y z w : Vec 2) :
    invTangent x y (add z w)=add (invTangent x y z) (invTangent x y w) := by
  funext i
  rw [add,invTangent,invTangent,invTangent,overlap_add,add]
  grind only

theorem invTangent_smul (x y : Vec 2) (a : Scalar) (z : Vec 2) :
    invTangent x y (smul a z)=smul a (invTangent x y z) := by
  funext i
  rw [smul,invTangent,invTangent,overlap_smul_left,smul]
  grind only

theorem overlap_tangent (x y z : Vec 2) :
    overlap (tangent x y z) y=overlap z y*(base x y)⁻¹*(base x y)⁻¹ := by
  have hx := overlap_two x y
  have hz := overlap_two z y
  have hb : base x y=1+overlap x y := rfl
  rw [overlap_two,tangent_apply,tangent_apply]
  grind only

theorem overlap_invTangent (x y z : Vec 2) :
    overlap (invTangent x y z) y=overlap z y*base x y*base x y := by
  have hx := overlap_two x y
  have hz := overlap_two z y
  have hb : base x y=1+overlap x y := rfl
  rw [overlap_two,invTangent,invTangent]
  grind only

theorem tangent_invTangent (x y z : Vec 2) (h : base x y≠0) :
    tangent x y (invTangent x y z)=z := by
  have hi := Lean.Grind.Field.mul_inv_cancel h
  funext i
  rw [tangent_apply,overlap_invTangent,invTangent]
  grind only

theorem invTangent_tangent (x y z : Vec 2) (h : base x y≠0) :
    invTangent x y (tangent x y z)=z := by
  have hi := Lean.Grind.Field.mul_inv_cancel h
  funext i
  rw [invTangent,overlap_tangent,tangent_apply]
  grind only

theorem difference (x y z : Vec 2) (h : base x y≠0) (k : base (add x z) y≠0) :
    sub (proj (add x z) y) (proj x y) =
      smul (base x y*(base (add x z) y)⁻¹) (tangent x y z) := by
  have hi := Lean.Grind.Field.mul_inv_cancel h
  have hj := Lean.Grind.Field.mul_inv_cancel k
  have hb := base_add x y z
  funext i
  simp only [sub,proj,smul,tangent_apply,add]
  grind only

/-- At a pole increment z, the increment 2z lands off the pole.
This makes doubling sufficient for uniqueness on the entire vector space. -/
theorem tangent_unique (x y : Vec 2) (h : base x y≠0) (T : Vec 2 → Vec 2)
    (hd : ∀ z, T (add z z)=add (T z) (T z))
    (he : ∀ z, base (add x z) y≠0 →
      sub (proj (add x z) y) (proj x y)=smul (base x y*(base (add x z) y)⁻¹) (T z)) :
    T=tangent x y := by
  have agree (z : Vec 2) (k : base (add x z) y≠0) : T z=tangent x y z := by
    have hi := Lean.Grind.Field.mul_inv_cancel h
    have hj := Lean.Grind.Field.mul_inv_cancel k
    funext i
    have hh := congrFun ((he z k).symm.trans (difference x y z h k)) i
    rw [smul,smul] at hh
    grind only
  funext z
  by_cases k : base (add x z) y=0
  · have hk : base (add x (add z z)) y≠0 := by
      rw [base_add] at k
      rw [base_add,overlap_add]
      grind only
    have hh := agree _ hk
    rw [hd,tangent_add] at hh
    funext i
    have hi := congrFun hh i
    rw [add,add] at hi
    have hn : (2 : Scalar)≠0 := NativeCauchyScalars.two_ne_zero
    grind only
  · exact agree z k

#print axioms tangent_invTangent
#print axioms invTangent_tangent
#print axioms difference
#print axioms tangent_unique
end Concise.NativeShear
