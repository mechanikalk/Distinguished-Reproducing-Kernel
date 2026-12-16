import OrderBase
set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
namespace Concise.FieldModel.Ordered
open Base
variable {F : Type} [Base F]
open Quadratic (norm norm_ne mul_ne factor_zero sq_zero)
variable {a b c d : F}

theorem nn_zero : pos (𝟘 : F) := by
  have p : pos ((𝟘 : F)*𝟘) := pos_square (𝟘 : F)
  rw [zero_mul] at p
  exact p

theorem nn_one : pos (𝟙 : F) := by
  have p : pos ((𝟙 : F)*𝟙) := pos_square (𝟙 : F)
  rw [mul1] at p
  exact p

theorem opposite_zero (ha : pos a) (hb : pos (-a)) : a=𝟘 :=
  pos_cancel _ _ ha hb (addN _)

theorem rad_nonzero (D : Rad F) : D.d ≠ 𝟘 :=
  fun e => D.nonsquare 𝟘 ((zero_mul _).trans e.symm)

theorem cone_emb (D : Rad F) (x : F) : Cone D x 𝟘 ↔ pos x := by
  unfold Cone norm
  rw [zero_mul, mul_zero, neg_zero, add0]
  constructor
  · rintro (h|h)
    · exact h.1
    have z := sq_zero (opposite_zero (pos_square x) h.2)
    rw [z]
    exact nn_zero
  exact fun p => .inl ⟨p,pos_square x⟩

theorem cone_square (s : Total F) (D : Rad F) (a b : F) :
    Cone D (a*a + D.d*(b*b)) (a*b+b*a) := by
  left
  refine ⟨pos_add _ _ (pos_square a) (s.mul D.nd (pos_square b)),?_⟩
  rw [← Quadratic.norm_of_square (u:=a) (v:=b) (d:=D.d) rfl rfl]
  exact pos_square _

theorem cone_total (s : Total F) (D : Rad F) (a b : F) :
    Cone D a b ∨ Cone D (-a) (-b) := by
  have eq : norm D.d (-a) (-b) = norm D.d a b := by bring_nf [norm]
  unfold Cone
  rw [eq]
  rcases s.total (norm D.d a b) with p|p
  · exact (s.total a).imp (fun h => .inl ⟨h,p⟩) (fun h => .inl ⟨h,p⟩)
  exact (s.total b).imp (fun h => .inr ⟨h,p⟩) (fun h => .inr ⟨h,p⟩)

def cone_dec (s : Total F) (D : Rad F) (a b : F) : Decidable (Cone D a b) := by
  unfold Cone
  letI := s.dec a
  letI := s.dec b
  letI := s.dec (norm D.d a b)
  letI := s.dec (-norm D.d a b)
  exact inferInstance

theorem cone_cancel (s : Total F) (D : Rad F) {a b c d : F} :
    Cone D a b → Cone D c d → a+c=𝟘 → b+d=𝟘 → a=𝟘 ∧ b=𝟘 := by
  intro x y e f
  have ec := neg_unique e
  have ed := neg_unique f
  subst c d
  have eq : norm D.d (-a) (-b) = norm D.d a b := by bring_nf [norm]
  unfold Cone at y
  rw [eq] at y
  have zero (z : norm D.d a b = 𝟘) : a=𝟘 ∧ b=𝟘 := by
    by_cases ha : a=𝟘
    · by_cases hb : b=𝟘
      · exact ⟨ha,hb⟩
      exact (norm_ne D.nonsquare (fun _ h => hb h) z).elim
    exact (norm_ne D.nonsquare (fun h _ => ha h) z).elim
  rcases x with u|u <;> rcases y with v|v
  · have ha := opposite_zero u.1 v.1
    have np := u.2
    unfold norm at np
    rw [ha,zero_mul,zero_add] at np
    exact ⟨ha,sq_zero (factor_zero (rad_nonzero D)
      (opposite_zero (s.mul D.nd (pos_square b)) np))⟩
  · exact zero (opposite_zero u.2 v.2)
  · exact zero (opposite_zero v.2 u.2)
  have hb := opposite_zero u.1 v.1
  have np := u.2
  unfold norm at np
  rw [hb,zero_mul,mul_zero,neg_zero,add0] at np
  exact ⟨sq_zero (opposite_zero (pos_square a) np),hb⟩

theorem cone_succ (s : Total F) (D : Rad F) (x : Cone D a b) :
    Cone D (𝟙+a) b := by
  rcases x with h|h
  · left
    refine ⟨pos_add _ _ nn_one h.1,?_⟩
    have e : norm D.d (𝟙+a) b = 𝟙+(a+a)+norm D.d a b := by bring_nf [norm]
    rw [e]
    exact pos_add _ _ (pos_add _ _ nn_one (pos_add _ _ h.1 h.1)) h.2
  rcases s.total (norm D.d (𝟙+a) b) with p|p
  · rcases s.total (𝟙+a) with q|q
    · exact .inl ⟨q,p⟩
    have e : norm D.d (𝟙+a) b + -norm D.d a b + (-(𝟙+a) + -(𝟙+a)) = -𝟙 := by
      bring_nf [norm]
    have bad := pos_add _ _ (pos_add _ _ p h.2) (pos_add _ _ q q)
    exact (one_ne_zero (opposite_zero nn_one (Eq.mp (congrArg pos e) bad))).elim
  exact .inr ⟨h.1,p⟩

#print axioms cone_square
#print axioms cone_succ
#print axioms cone_cancel
#print axioms cone_dec
end Concise.FieldModel.Ordered
