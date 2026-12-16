import CycleForms

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.ClaudeModel.CycleForms
open Fld
variable {F : Type} [Fld F] {c : F}

def act (c : F) (x : P3 F) : P3 F := (c*x.1, sm c x.2)

theorem compact_chart (x y : Pt F) : hh (up x) (up y) = 𝟙 + h x y := by
  fring [hh,up,h]

theorem hyperbolic_chart (x y : Pt F) : hhMinus (up x) (up y) = 𝟙 + -(h x y) := by
  fring [hhMinus,up,h]

theorem commute (c : F) (v : Pt F) (x : P3 F) :
    boost v (act c x) = act c (boost v x) := by
  change (h (sm c x.2) v, sm (c*x.1) v) = (c*h x.2 v, sm c (sm x.1 v))
  rw [h_sm_left]
  apply congrArg (fun z => (c*h x.2 v,z))
  exact pair_eq (mulA _ _ _) (mulA _ _ _)

theorem dual_rotation (sk : c† = -c) (v : Pt F) (x : P3 F) :
    compact (sm c v) x = act c (boost v x) := by
  change (-(h x.2 (sm c v)),sm x.1 (sm c v)) = (c*h x.2 v,sm c (sm x.1 v))
  rw [h_sm_right,sk,neg_mul,neg_neg]
  apply congrArg (fun z => (c*h x.2 v,z))
  exact pair_eq (mul_left_comm _ _ _) (mul_left_comm _ _ _)

theorem act_twice (c : F) (x : P3 F) :
    act c (act c x) = act (c*c) x := by
  unfold act sm
  dsimp only
  rw [mulA c c, mulA c c, mulA c c]

/-- Slide the change of form across an arbitrary adjacent product. -/
theorem shift (sk : c† = -c) (v w : Pt F) (x : P3 F) :
    compact (sm c v) (boost w x) = boost v (compact (sm c w) x) := by
  rw [dual_rotation sk,dual_rotation sk,commute]

theorem sign (sq : c*c = -𝟙) (sk : c† = -c) (v w : Pt F) (x : P3 F) :
    compact (sm c v) (compact (sm c w) x) = act (-𝟙) (boost v (boost w x)) := by
  rw [dual_rotation sk,dual_rotation sk,commute,act_twice,sq]

/-- No linearity, surjectivity or phase law for d is assumed. One test
    input in the mixed product forces d on every spatial direction. -/
theorem shift_iff (d : Pt F → Pt F) :
    (∀ v w x, compact (d v) (boost w x) = boost v (compact (d w) x)) ↔
      ∃ c : F, c† = -c ∧ ∀ v, d v = sm c v := by
  constructor
  · intro prod
    let a := -(h pe (d pe))
    have all (v : Pt F) : d v = sm a v := by
      have test : sm (h pe pe) (d v) = sm a v :=
        congrArg Prod.snd (prod v pe (𝟘,pe))
      rw [h_pe] at test
      change sm 𝟙 (d v) = _ at test
      unfold sm at test
      rw [one_mul,one_mul] at test
      exact test
    have sa : a = -a† := by
      calc
        a = -(h pe (d pe)) := rfl
        _ = -a† := by rw [all pe,h_sm_right,h_pe]; exact congrArg Neg.neg (mul1 _)
    exact ⟨a,(neg_neg _).symm.trans (congrArg Neg.neg sa.symm),all⟩
  rintro ⟨a,sk,all⟩ v w x
  rw [all,all]
  exact shift sk v w x

/-- Both product identities together determine a skew square root of -1.
    The converse verifies all products, including different directions. -/
theorem products_iff (d : Pt F → Pt F) :
    ((∀ v w x, compact (d v) (boost w x) = boost v (compact (d w) x)) ∧
     (∀ v w x, compact (d v) (compact (d w) x) = act (-𝟙) (boost v (boost w x)))) ↔
      ∃ c : F, c*c = -𝟙 ∧ c† = -c ∧ ∀ v, d v = sm c v := by
  constructor
  · rintro ⟨move,prod⟩
    obtain ⟨a,sk,all⟩ := (shift_iff d).mp move
    have test := prod pe pe (𝟙,po)
    rw [all,dual_rotation sk,dual_rotation sk,commute,act_twice] at test
    have eq : (a*a)*h (sm 𝟙 pe) pe = -𝟙*h (sm 𝟙 pe) pe := congrArg Prod.fst test
    rw [h_sm_left,h_pe,one_mul] at eq
    change (a*a)*𝟙 = -𝟙*𝟙 at eq
    rw [mul1,mul1] at eq
    exact ⟨a,eq,sk,all⟩
  rintro ⟨a,sq,sk,all⟩
  refine ⟨(shift_iff d).mpr ⟨a,sk,all⟩,?_⟩
  intro v w x
  rw [all,all]
  exact sign sq sk v w x

#print axioms act
#print axioms compact_chart
#print axioms hyperbolic_chart
#print axioms commute
#print axioms dual_rotation
#print axioms act_twice
#print axioms shift
#print axioms sign
#print axioms shift_iff
#print axioms products_iff
end Concise.ClaudeModel.CycleForms
