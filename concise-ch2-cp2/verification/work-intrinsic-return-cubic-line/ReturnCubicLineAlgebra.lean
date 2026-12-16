import ReturnCubicLineData


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.FieldModel Concise.FieldModel.Base
open Concise.FieldModel.Ordered

variable {F : Type}

theorem cu_ext {x y : F × F × F} (a : x.1 = y.1) (b : x.2.1 = y.2.1)
    (c : x.2.2 = y.2.2) : x = y :=
  Prod.ext a (Prod.ext b c)

variable [Base F]

theorem cu_add_assoc (x y z : F × F × F) :
    cu_plus (cu_plus x y) z = cu_plus x (cu_plus y z) :=
  cu_ext (addA _ _ _) (addA _ _ _) (addA _ _ _)

theorem cu_add_comm (x y : F × F × F) : cu_plus x y = cu_plus y x :=
  cu_ext (addC _ _) (addC _ _) (addC _ _)

theorem cu_add_zero (x : F × F × F) : cu_plus x (cu_scalar Base.zero) = x :=
  cu_ext (add0 _) (add0 _) (add0 _)

theorem cu_add_neg (x : F × F × F) : cu_plus x (cu_neg x) = cu_scalar Base.zero :=
  cu_ext (addN _) (addN _) (addN _)

theorem cu_mul_assoc (x y z : F × F × F) :
    cu_mul (cu_mul x y) z = cu_mul x (cu_mul y z) := by
  apply cu_ext <;> bring_nf [cu_mul]

theorem cu_mul_comm (x y : F × F × F) : cu_mul x y = cu_mul y x := by
  apply cu_ext <;> bring_nf [cu_mul]

theorem cu_mul_one (x : F × F × F) : cu_mul x (cu_scalar Base.one) = x := by
  apply cu_ext <;> bring_nf [cu_mul,cu_scalar]

theorem cu_mul_add (x y z : F × F × F) :
    cu_mul x (cu_plus y z) = cu_plus (cu_mul x y) (cu_mul x z) := by
  apply cu_ext <;> bring_nf [cu_mul,cu_plus]

theorem cu_one_ne_zero : cu_scalar (Base.one : F) ≠ cu_scalar Base.zero :=
  fun h => Base.one_ne_zero (congrArg Prod.fst h)

theorem cu_scalar_mul (a b : F) :
    cu_mul (cu_scalar a) (cu_scalar b) = cu_scalar (a*b) := by
  apply cu_ext <;> bring_nf [cu_mul,cu_scalar]

theorem cu_mul_adj (x : F × F × F) : cu_mul x (cu_adj x) = cu_scalar (cu_norm x) := by
  apply cu_ext
  · rfl
  · bring_nf [cu_mul,cu_adj,cu_scalar]
  · bring_nf [cu_mul,cu_adj,cu_scalar]

theorem cu_adj_mul (x y : F × F × F) :
    cu_adj (cu_mul x y) = cu_mul (cu_adj x) (cu_adj y) := by
  apply cu_ext <;> bring_nf [cu_mul,cu_adj]

/-- Compute the norm of a product by multiplying the two adjugates first. -/
theorem cu_norm_mul (x y : F × F × F) : cu_norm (cu_mul x y) = cu_norm x * cu_norm y := by
  have eq : cu_scalar (cu_norm (cu_mul x y)) = cu_scalar (cu_norm x * cu_norm y) := by
    rw [← cu_mul_adj,cu_adj_mul,cu_mul_assoc,← cu_mul_assoc y,cu_mul_comm y (cu_adj x),
      cu_mul_assoc (cu_adj x),← cu_mul_assoc x,cu_mul_adj,cu_mul_adj,cu_scalar_mul]
  exact congrArg Prod.fst eq

theorem cu_norm_neg (x : F × F × F) : cu_norm (cu_neg x) = -(cu_norm x) := by
  bring_nf [cu_norm,cu_mul,cu_neg,cu_adj]

theorem cu_inv_zero : cu_inv (cu_scalar (Base.zero : F)) = cu_scalar Base.zero := by
  unfold cu_inv
  apply cu_ext <;> bring_nf [cu_mul,cu_scalar,cu_adj]
/-- Over a field missing the cube root of two the homogeneous
    equation forces both arguments to vanish, including at zero. -/
theorem cu_cross_cube (h : cb_missing F) (x y : F)
    (e : x*x*x = (Base.one + Base.one)*(y*y*y)) :
    x = Base.zero ∧ y = Base.zero := by
  cases Base.dec y Base.zero with
  | isTrue z =>
    subst y
    exact ⟨cb_injective (Eq.trans e (by bring_nf)),rfl⟩
  | isFalse nz =>
    apply False.elim
    apply h (x * Base.inv y)
    calc
      _ = (x*x*x) * (Base.inv y * Base.inv y * Base.inv y) := by bring_nf
      _ = (Base.one + Base.one)*(y*y*y) * (Base.inv y * Base.inv y * Base.inv y) := by rw [e]
      _ = (Base.one + Base.one)*(y*Base.inv y)*(y*Base.inv y)*(y*Base.inv y) := by bring_nf
      _ = _ := by rw [mulI nz,mul1,mul1,mul1]

/-- Eliminating the quadratic term from a + b r + c r² and r³ − 2
    gives the last two coordinates of the adjugate. Their cubes
    satisfy the following polynomial identity over the ground field. -/
theorem cu_eliminate (x : F × F × F) :
    let u := (cu_adj x).2.1
    let v := (cu_adj x).2.2
    u*u*u + -((Base.one + Base.one)*(v*v*v)) =
      ((Base.one + Base.one)*(x.2.2*x.2.2*x.2.2) + -(x.2.1*x.2.1*x.2.1))*cu_norm x := by
  dsimp only
  bring_nf [cu_norm,cu_mul,cu_adj]

theorem cu_norm_scalar (a : F) : cu_norm (cu_scalar a) = a*a*a := by
  bring_nf [cu_norm,cu_scalar,cu_mul,cu_adj]

/-- If the norm vanishes, elimination gives first u³ = 2v³ and
    then b³ = 2c³. No division by a possibly zero coefficient occurs. -/
theorem cu_norm_zero (h : cb_missing F) (x : F × F × F) :
    cu_norm x = Base.zero ↔ x = cu_scalar Base.zero := by
  constructor
  · rintro e
    have k := cu_eliminate x
    dsimp only at k
    rw [e,Base.mul_zero] at k
    obtain ⟨u,v⟩ := cu_cross_cube h _ _ (Quadratic.sub_zero k)
    obtain ⟨a,b,c⟩ := x
    have ab : (Base.one + Base.one)*(c*c) = a*b := Quadratic.sub_zero u
    have ac : b*b = a*c := Quadratic.sub_zero v
    have bc : b*b*b = (Base.one + Base.one)*(c*c*c) := by
      calc
        _ = a*c*b := by rw [ac]
        _ = a*b*c := by bring_nf
        _ = (Base.one + Base.one)*(c*c)*c := by rw [ab]
        _ = _ := mulA _ _ _
    obtain ⟨hb,hc⟩ := cu_cross_cube h b c bc
    subst b c
    change cu_norm (cu_scalar a) = Base.zero at e
    rw [cu_norm_scalar] at e
    exact congrArg cu_scalar (cb_injective (Eq.trans e (by bring_nf)))
  intro e
  rw [e,cu_norm_scalar,Base.mul_zero]

theorem cu_mul_inv (h : cb_missing F) (x : F × F × F) (hx : x ≠ cu_scalar Base.zero) :
    cu_mul x (cu_inv x) = cu_scalar Base.one := by
  have n : cu_norm x ≠ Base.zero := fun z => hx ((cu_norm_zero h x).mp z)
  unfold cu_inv
  rw [cu_mul_comm (cu_scalar _),← cu_mul_assoc,cu_mul_adj,cu_scalar_mul,mulI n]

#print axioms cu_ext
#print axioms cu_add_assoc
#print axioms cu_add_comm
#print axioms cu_add_zero
#print axioms cu_add_neg
#print axioms cu_mul_assoc
#print axioms cu_mul_comm
#print axioms cu_mul_one
#print axioms cu_mul_add
#print axioms cu_one_ne_zero
#print axioms cu_scalar_mul
#print axioms cu_mul_adj
#print axioms cu_adj_mul
#print axioms cu_norm_mul
#print axioms cu_norm_neg
#print axioms cu_inv_zero
#print axioms cu_cross_cube
#print axioms cu_eliminate
#print axioms cu_norm_scalar
#print axioms cu_norm_zero
#print axioms cu_mul_inv
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
