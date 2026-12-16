import OrderFloor

/- Uniform separation estimates in any fixed scalar field. They only use
   the cone of squares and closure of sums of two squares. -/
set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
namespace Concise.FieldModel.Mesh
open ClaudeModel ClaudeModel.Fld
variable {F : Type} [Fld F]

theorem sq_prod {x : F} : Square (x*x) := ⟨x,rfl⟩

theorem sq_cancel (fix : ∀ x : F, x†=x) {x y : F}
    (a : Square x) (b : Square y) (g : x+y=𝟘) : x=𝟘 := by
  obtain ⟨p,rfl⟩ := a
  obtain ⟨q,rfl⟩ := b
  have eq : p*p† + q*q† = 𝟘 := by rw [fix p,fix q]; exact g
  rw [(Fld.aniso p q eq).1,zero_mul]

theorem sq_inv {x : F} (a : Square x) (nz : x≠𝟘) : Square (Fld.inv x) := by
  have eq : x * (Fld.inv x * Fld.inv x) = Fld.inv x := by rw [← mulA,mulI nz,one_mul]
  exact Eq.mp (congrArg Square eq) (sq_mul a sq_prod)

theorem cast_pos (fix : ∀ x : F, x†=x) {n : Nat} (h : 0<n) : count F n ≠ 𝟘 := by
  cases n with
  | zero => exact (Nat.lt_irrefl _ h).elim
  | succ n => exact count_ne fix n

theorem cast_one (F : Type) [Fld F] : count F 1 = 𝟙 := zero_add _

theorem cast_four (F : Type) [Fld F] : count F 4 = 𝟙+𝟙+𝟙+𝟙 := by
  change count F 1+𝟙+𝟙+𝟙 = _
  rw [cast_one]

theorem nat_ratio (fix : ∀ x : F, x†=x) {x : F} {a b : Nat}
    (hb : 0<b) (h : count F b*x=count F a) : Square x := by
  have g := sq_mul (sq_inv (sq_count fix b) (cast_pos fix hb)) (sq_count fix a)
  rw [← h,← mulA,mulC (Fld.inv _),mulI (cast_pos fix hb),one_mul] at g
  exact g

theorem strict_add (fix : ∀ x : F, x†=x) {x y : F}
    (h : Square x ∧ x≠𝟘) (g : Square y) : Square (x+y) ∧ x+y≠𝟘 :=
  ⟨sq_add fix h.1 g,fun eq => h.2 (sq_cancel fix h.1 g eq)⟩

theorem strict_cancel {x y : F} (h : Square (x*y) ∧ x*y≠𝟘)
    (g : Square x) (p : x≠𝟘) : Square y ∧ y≠𝟘 := by
  have v := sq_mul (sq_inv g p) h.1
  rw [← mulA,mulC (Fld.inv _),mulI p,one_mul] at v
  exact ⟨v,fun eq => h.2 ((congrArg (fun z => x*z) eq).trans (mul_zero _))⟩

theorem strict_gap (fix : ∀ x : F, x†=x) {a b : Nat} (l : a<b) :
    Square (count F b + -count F a) ∧ count F b + -count F a≠𝟘 := by
  have eq : count F b + -count F a = count F (b-a) := by
    apply add_cancel (a:=count F a)
    rw [← count_add F a (b-a),Rational.N.add_sub_of_le (Nat.le_of_lt l)]
    fring
  rw [eq]
  exact ⟨sq_count fix _,cast_pos fix (Rational.N.sub_pos_of_lt l)⟩

theorem one_plus (fix : ∀ x : F, x†=x) {y : F}
    (h : Square (𝟙 + -(y*y)) ∧ 𝟙 + -(y*y) ≠ 𝟘) :
    Square (𝟙 + y) ∧ 𝟙+y≠𝟘 := by
  have t := strict_add fix h (sq_prod (x:=𝟙 + y))
  rw [show (𝟙 + -(y*y)) + (𝟙+y)*(𝟙+y) = count F 2 * (𝟙+y) by
    change _ = (count F 1+𝟙) * (𝟙+y)
    rw [cast_one]
    fring] at t
  exact strict_cancel t (sq_count fix 2) (cast_pos fix (Nat.succ_pos _))

theorem narrow (fix : ∀ x : F, x†=x) {x y : F} {k m : Nat} (p : 4*k < m)
    (ys : Square y) (g : x+y = (𝟙+𝟙+𝟙+𝟙)*Fld.inv (count F m)) :
    Square (𝟙 + -(count F k*x)) ∧ 𝟙 + -(count F k*x) ≠ 𝟘 := by
  have nz := cast_pos fix (Nat.lt_of_le_of_lt (Nat.zero_le _) p)
  have bound : count F m * (x+y) = count F 4 := by
    rw [g,cast_four,mul_left_comm,mulI nz,mul1]
  have l : count F m * (𝟙 + -(count F k*x)) =
      (count F m + -count F (4*k)) + count F m*count F k*y := by
    rw [count_mul F 4,← bound]
    fring
  apply strict_cancel (x:=count F m) _ (sq_count fix m) nz
  rw [l]
  exact strict_add fix (strict_gap fix p) (sq_mul (sq_mul (sq_count fix m) (sq_count fix k)) ys)

theorem squeeze (fix : ∀ x : F, x†=x) {x y : F} {d m : Nat} (p : 4*(d*d) < m)
    (ys : Square y) (g : x*x+y = (𝟙+𝟙+𝟙+𝟙)*Fld.inv (count F m)) :
    (Square (𝟙 + count F d*x) ∧ 𝟙 + count F d*x ≠ 𝟘) ∧
      (Square (𝟙 + -(count F d*x)) ∧ 𝟙 + -(count F d*x) ≠ 𝟘) := by
  have h := narrow fix p ys g
  rw [count_mul F d, show count F d*count F d*(x*x) = count F d*x*(count F d*x) by fring] at h
  refine ⟨one_plus fix h,one_plus fix ?_⟩
  rw [show -(count F d*x) * -(count F d*x) = count F d*x*(count F d*x) by fring]
  exact h

#print axioms sq_prod
#print axioms sq_cancel
#print axioms sq_inv
#print axioms cast_pos
#print axioms cast_one
#print axioms cast_four
#print axioms nat_ratio
#print axioms strict_add
#print axioms strict_cancel
#print axioms strict_gap
#print axioms one_plus
#print axioms narrow
#print axioms squeeze
end Concise.FieldModel.Mesh
