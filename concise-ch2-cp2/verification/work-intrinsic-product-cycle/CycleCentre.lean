import CycleReturn

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.ClaudeModel.CycleForms
open Fld
variable {F : Type} [Fld F] {c : F}

/-- Anisotropy eliminates the fixed possibility for a square root of -1. -/
theorem forced_skew (sq : c*c = -𝟙) : c† = -c := by
  have ns : c† + -c ≠ 𝟘 := by
    intro z
    have eq : c = c† := neg_inj (neg_unique z)
    have h : c*c† + 𝟙*𝟙† = 𝟘 := by rw [← eq,cj1,mul1,sq,neg_add]
    exact Fld.one_ne_zero (Fld.aniso c _ h).2
  have ss : c†*c† = -𝟙 := by rw [← cjM,sq,cjN,cj1]
  apply mul_cancel ns
  calc
    _ = (c†*c† + - (c*c)) + (c† + -c) * -c := by fring
    _ = _ := by rw [sq,ss,addN,zero_add]

/-- Centrality and the square alone suffice. Even linearity and skew
    adjointness of the unknown operator follow. -/
theorem square_commutant (J : P3 F → P3 F) :
    ((∀ v x, J (boost v x) = boost v (J x)) ∧ (∀ x, J (J x) = act (-𝟙) x)) ↔
      ∃ a : F, a*a = -𝟙 ∧ a† = -a ∧ CycleForms.Compatible (sm a) ∧
        (∀ x, J x = act a x) ∧ (∀ x y, hh (J x) y = -(hh x (J y))) ∧
        (∀ v x, compact (sm a v) x = J (boost v x)) := by
  constructor
  · rintro ⟨comm,square⟩
    obtain ⟨a,u⟩ := scalar_of_commute J comm
    have all (x) : J x = act a x := u x
    have test := square (𝟙,po)
    rw [all,all,act_twice] at test
    have sq : (a*a)*𝟙 = -𝟙*𝟙 := congrArg Prod.fst test
    rw [mul1,mul1] at sq
    have sk := forced_skew sq
    refine ⟨a,sq,sk,(exact_iff _).mpr ⟨a,sq,sk,fun _ => rfl⟩,all,?_,
      fun v x => (dual_rotation sk v x).trans (all _).symm⟩
    intro x y
    have left : hh (act a x) y = a*hh x y := by fring [hh,act,sm]
    have right : hh x (act a y) = a†*hh x y := by fring [hh,act,sm]
    rw [all,all,left,right,sk,neg_mul,neg_neg]
  rintro ⟨a,sq,_,_,all,_⟩
  exact ⟨fun v x => by rw [all,all,commute],fun x => by rw [all,all,act_twice,sq]⟩

/-- Inserting four changes of form at arbitrary consecutive factors
    recovers the ordered boost product exactly. -/
theorem four_products {d : Pt F → Pt F} (p : CycleForms.Compatible d)
    (u v w z : Pt F) (x : P3 F) :
    compact (d u) (compact (d v) (compact (d w) (compact (d z) x))) =
    boost u (boost v (boost w (boost z x))) := by
  have neg := ((products d).mp p).2
  rw [neg,neg,commute,commute,act_twice,neg_mul,mul_neg,mul1,neg_neg]
  exact Prod.ext (one_mul _) (pair_eq (one_mul _) (one_mul _))

/-- The same four-factor identity without changing directions already
    holds in the real model. It does not imply the mixed identity. -/
theorem same_direction_pair (v w : Pt F) (x : P3 F) :
    compact v (compact w x) = act (-𝟙) (boost v (boost w x)) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only [boost,compact,off,act,sm] <;> fring

#print axioms forced_skew
#print axioms square_commutant
#print axioms four_products
#print axioms same_direction_pair
end Concise.ClaudeModel.CycleForms
