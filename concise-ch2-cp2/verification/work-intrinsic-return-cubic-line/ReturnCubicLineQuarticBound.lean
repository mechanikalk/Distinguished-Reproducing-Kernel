import ReturnCubicLineQuarticDescent

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 750000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.FieldModel Concise.FieldModel.Base Concise.FieldModel.Rational

/-- The raw numerator gives an upper bound on the magnitude of every
    integer represented by this fraction, even if it is unreduced. -/
def cu_size (x : Rational.Q) : Nat := (unpack x).num.a + (unpack x).num.b

theorem cu_size_bound (x : Rational.Q) (k : Nat)
    (h : x = cu_nat k ∨ x = -cu_nat k) : k ≤ cu_size x := by
  have repr : frac (unpack x).num.a (unpack x).num.b (cu_den x) (cu_den_pos x) = x :=
    pack_unpack x
  have low : k ≤ k*cu_den x := Nat.le_mul_of_pos_right k (cu_den_pos x)
  rcases h with p|p
  · have e := (frac_eq _ _ _ k 0 1 (cu_den_pos x) Nat.zero_lt_one).mp (repr.trans p)
    rw [Nat.mul_one,Nat.zero_mul,Nat.add_zero,Nat.mul_one] at e
    have u : k*cu_den x ≤ (unpack x).num.a := by
      rw [e]
      exact Nat.le_add_left _ _
    exact Nat.le_trans (Nat.le_trans low u) (Nat.le_add_right _ _)
  have neg : -cu_nat k = frac 0 k 1 Nat.zero_lt_one := by
    rw [← cu_sub_fraction,cu_nat_zero,zero_add]
  have e := (frac_eq _ _ _ 0 k 1 (cu_den_pos x) Nat.zero_lt_one).mp
    (repr.trans (p.trans neg))
  rw [Nat.mul_one,Nat.mul_one,Nat.zero_mul,Nat.add_zero] at e
  have u : k*cu_den x ≤ (unpack x).num.b := by
    rw [← e]
    exact Nat.le_add_left _ _
  exact Nat.le_trans (Nat.le_trans low u) (Nat.le_add_left _ _)

/-- Any integral divisor of a nonzero integer is bounded by its magnitude. -/
theorem cu_divisor_bound {x y z : Rational.Q} {k : Nat}
    (hx : x = cu_nat k ∨ x = -cu_nat k) (hy : cu_int y)
    (nz : z ≠ Base.zero) (eq : x*y = z) : k ≤ cu_size z := by
  obtain ⟨m,hm⟩ := cu_sign hy
  have pos : 0 < m := by
    cases m with
    | zero =>
      rw [cu_nat_zero,neg_zero] at hm
      have yz := hm.elim id id
      exact (nz (eq.symm.trans (by rw [yz,mul_zero]))).elim
    | succ m => exact Nat.succ_pos _
  apply Nat.le_trans (Nat.le_mul_of_pos_right k pos)
  apply cu_size_bound
  rw [← eq,cu_nat_mul]
  rcases hx with e|e <;> rcases hm with f|f <;> rw [e,f]
  · exact Or.inl rfl
  · exact Or.inr (mul_neg _ _)
  · exact Or.inr (neg_mul _ _)
  · exact Or.inl (tm_nn rfl)

/-- For a nonzero root, cancel zero trailing coefficients and use the first
    nonzero coefficient. All cases fit in one symmetric integer interval. -/
theorem cu_integral_bound {x a b c : Rational.Q}
    (ha : cu_int a) (hb : cu_int b) (hc : cu_int c)
    (eq : x*x*x*x + a*(x*x) + b*x + c = Base.zero) :
    ∃ k : Nat, k ≤ cu_size a + cu_size b + cu_size c ∧
      (x = cu_nat k ∨ x = -cu_nat k) := by
  cases Base.dec x Base.zero with
  | isTrue z => exact ⟨0,Nat.zero_le _,Or.inl (z.trans cu_nat_zero.symm)⟩
  | isFalse nz =>
    have hx := cu_integral_root ha hb hc eq
    obtain ⟨k,hk⟩ := cu_sign hx
    refine ⟨k,?_,hk⟩
    have sq := cu_int_mul hx hx
    have first : x * -(x*x*x + a*x + b) = c := by
      apply Quadratic.sub_zero
      calc
        _ = -(x*x*x*x + a*(x*x) + b*x + c) := by bring_nf
        _ = Base.zero := by rw [eq,neg_zero]
    cases Base.dec c Base.zero with
    | isFalse nc =>
      have p := cu_int_add (cu_int_add (cu_int_mul sq hx) (cu_int_mul ha hx)) hb
      exact Nat.le_trans (cu_divisor_bound hk (cu_int_neg p) nc first) (Nat.le_add_left _ _)
    | isTrue cz =>
      have reduced := Quadratic.factor_zero nz (first.trans cz)
      have second : x * -(x*x + a) = b := by
        apply Quadratic.sub_zero
        exact Eq.trans (by bring_nf) reduced
      cases Base.dec b Base.zero with
      | isFalse nb =>
        have p := cu_divisor_bound hk (cu_int_neg (cu_int_add sq ha)) nb second
        exact Nat.le_trans (Nat.le_trans p (Nat.le_add_left _ _)) (Nat.le_add_right _ _)
      | isTrue bz =>
        have last := Quadratic.factor_zero nz (second.trans bz)
        have third : x * -x = a := by
          apply Quadratic.sub_zero
          exact Eq.trans (by bring_nf) last
        have na : a ≠ Base.zero := by
          intro az
          have nn := Quadratic.factor_zero nz (third.trans az)
          exact (nz ((neg_neg x).symm.trans ((congrArg (fun v => -v) nn).trans neg_zero)))
        have p := cu_divisor_bound hk (cu_int_neg hx) na third
        exact Nat.le_trans (Nat.le_trans p (Nat.le_add_right _ _)) (Nat.le_add_right _ _)

/-- Index the interval [-m,m] by 0 through m+m. -/
theorem cu_grid_cover {x : Rational.Q} {m k : Nat} (le : k ≤ m)
    (h : x = cu_nat k ∨ x = -cu_nat k) :
    ∃ i, i ≤ m + m ∧ cu_nat i + -cu_nat m = x := by
  rcases h with e|e
  · exact ⟨k+m,Nat.add_le_add_right le m,by rw [cu_nat_add,e]; bring_nf⟩
  have rem := N.add_sub_of_le le
  have bound : m-k ≤ m := Nat.le_trans (Nat.le_add_left _ k) (Nat.le_of_eq rem)
  refine ⟨m-k,Nat.le_trans bound (Nat.le_add_right _ _),?_⟩
  have u := congrArg cu_nat rem
  rw [cu_nat_add] at u
  rw [e,← u]
  bring_nf

#print axioms cu_size
#print axioms cu_size_bound
#print axioms cu_divisor_bound
#print axioms cu_integral_bound
#print axioms cu_grid_cover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
