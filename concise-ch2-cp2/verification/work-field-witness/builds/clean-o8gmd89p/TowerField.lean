import TowerOps

/- Transfer the field laws to the common carrier. Only a finite number of
   arguments occur in each identity, so they may all be read in one field. -/
set_option autoImplicit false
namespace Concise.FieldModel.Tower
open Base
variable (T : Tower)

theorem add_assoc (x y z : T.Limit) :
    T.add (T.add x y) z = T.add x (T.add y z) := by
  obtain ⟨n,a,b,c,rfl,rfl,rfl⟩ := T.represent3 x y z
  rw [T.at_add,T.at_add,T.at_add,T.at_add,addA]

theorem add_comm (x y : T.Limit) : T.add x y = T.add y x := by
  obtain ⟨n,a,b,rfl,rfl⟩ := T.represent2 x y
  rw [T.at_add,T.at_add,addC]

theorem add_zero (x : T.Limit) : T.add x T.zero = x := by
  obtain ⟨n,a,rfl⟩ := T.represent x
  rw [T.zero_at n,T.at_add,add0]

theorem add_neg (x : T.Limit) : T.add x (T.neg x) = T.zero := by
  obtain ⟨n,a,rfl⟩ := T.represent x
  rw [T.zero_at n,T.at_neg,T.at_add,addN]

theorem mul_assoc (x y z : T.Limit) :
    T.mul (T.mul x y) z = T.mul x (T.mul y z) := by
  obtain ⟨n,a,b,c,rfl,rfl,rfl⟩ := T.represent3 x y z
  rw [T.at_mul,T.at_mul,T.at_mul,T.at_mul,mulA]

theorem mul_comm (x y : T.Limit) : T.mul x y = T.mul y x := by
  obtain ⟨n,a,b,rfl,rfl⟩ := T.represent2 x y
  rw [T.at_mul,T.at_mul,mulC]

theorem mul_one (x : T.Limit) : T.mul x T.one = x := by
  obtain ⟨n,a,rfl⟩ := T.represent x
  rw [T.one_at n,T.at_mul,mul1]

theorem mul_add (x y z : T.Limit) :
    T.mul x (T.add y z) = T.add (T.mul x y) (T.mul x z) := by
  obtain ⟨n,a,b,c,rfl,rfl,rfl⟩ := T.represent3 x y z
  rw [T.at_add,T.at_mul,T.at_mul,T.at_mul,T.at_add,mulD]

theorem mul_inv (x : T.Limit) (h : x ≠ T.zero) : T.mul x (T.inv x) = T.one := by
  obtain ⟨n,a,rfl⟩ := T.represent x
  have m : a ≠ 𝟘 := fun e => h ((congrArg (T.atStage n) e).trans (T.zero_at n).symm)
  rw [T.at_inv,T.at_mul,mulI m,T.one_at n]

theorem one_ne_zero : T.one ≠ T.zero :=
  fun h => Base.one_ne_zero (T.at_inj 0 h)

theorem inv_zero : T.inv T.zero = T.zero := by
  rw [T.zero_at 0,T.at_inv,Base.inv_zero]

theorem square_zero {F : Type} [Base F] {x : F} (h : x*x = 𝟘) : x = 𝟘 := by
  cases Base.dec x 𝟘 with
  | isTrue p => exact p
  | isFalse p =>
    have e : (x*x)*Base.inv x = 𝟘 := (congrArg (· * Base.inv x) h).trans (Base.zero_mul _)
    rw [mulA,mulI p,mul1] at e
    exact e

theorem aniso (x y : T.Limit) (h : T.add (T.mul x x) (T.mul y y) = T.zero) :
    x=T.zero ∧ y=T.zero := by
  obtain ⟨n,a,b,rfl,rfl⟩ := T.represent2 x y
  rw [T.at_mul,T.at_mul,T.at_add,T.zero_at n] at h
  have eq := T.at_inj n h
  have u := square_zero (Base.pos_cancel _ _ (Base.pos_square a) (Base.pos_square b) eq)
  have v := square_zero (Base.pos_cancel _ _ (Base.pos_square b) (Base.pos_square a)
    ((addC _ _).trans eq))
  rw [T.zero_at n,u,v]
  exact ⟨rfl,rfl⟩

/- Every code is already live at its own index. Hence the element requested
   for this step is exactly the one represented by that code. -/
theorem root_one_add (x : T.Limit) :
    ∃ y, T.mul y y = T.add T.one (T.mul x x) := by
  let n := T.key x
  let a := T.read n n
  have e : T.atStage n a = x := T.read_key x (index_le _)
  obtain ⟨y,m⟩ := T.adjoin n
  refine ⟨T.atStage (n+1) y,?_⟩
  apply (T.at_mul _ _ _).trans
  apply (congrArg (T.atStage _) m).trans
  apply (T.embed_next n (𝟙+a*a)).trans
  exact ((congrArg (T.add T.one) (congrArg (fun w => T.mul w w) e.symm)).trans
    ((congrArg (T.add T.one) (T.at_mul _ _ _)).trans
      ((congrArg (fun u => T.add u (T.atStage n (a*a))) (T.one_at n)).trans
        (T.at_add _ _ _)))).symm

theorem square_product (x y : T.Limit) :
    T.mul (T.mul x y) (T.mul x y) = T.mul (T.mul x x) (T.mul y y) := by
  rw [T.mul_assoc,T.mul_assoc,← T.mul_assoc y,T.mul_comm y x,T.mul_assoc]

theorem pyth (x y : T.Limit) :
    ∃ t, T.mul t t = T.add (T.mul x x) (T.mul y y) := by
  cases T.dec x T.zero with
  | isTrue e =>
    subst x
    refine ⟨y,?_⟩
    obtain ⟨n,a,rfl⟩ := T.represent y
    rw [T.zero_at n,T.at_mul,T.at_mul,T.at_add,Base.zero_mul,Base.zero_add]
  | isFalse e =>
    let q := T.mul y (T.inv x)
    have k : T.mul x q = y := by
      unfold q
      rw [← T.mul_assoc,T.mul_comm x y,T.mul_assoc,T.mul_inv x e,T.mul_one]
    obtain ⟨u,h⟩ := T.root_one_add q
    refine ⟨T.mul x u,?_⟩
    rw [T.square_product,h,T.mul_add,T.mul_one,← T.square_product x q,k]

#print axioms mul_inv
#print axioms one_ne_zero
#print axioms aniso
#print axioms root_one_add
#print axioms pyth
end Concise.FieldModel.Tower
