import CyclePartner
import CycleCommute

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.ClaudeModel.CycleForms
open Fld
variable {F : Type} [Fld F] {c : F}

open Concise.FieldModel

/-- Only a single vanishing label is needed to fix the scale once the
    mixed products agree. All further labels are then preserved. -/
theorem one_label {c : F} (sk : c† = -c) :
    compactPoint (sm c pe) (sm c (sm (-𝟙) pe)) = po ↔ c*c = -𝟙 := by
  constructor
  · intro hit
    have z := congrArg Prod.fst hit
    have q : Q (sm c pe) (sm c (sm (-𝟙) pe)) := by
      apply (Q_iff_kernel _ _).mpr
      rw [kk_up]
      exact z
    unfold Q at q
    rw [h_sm_left,h_sm_right,h_sm_right,h_pe,sk,cjN,cj1] at q
    have eq : c * (-c * (-𝟙 * ((pe : Pt F).1))) = c*c := by fring [pe]
    exact eq.symm.trans q
  intro sq
  have eq : h (sm c pe) (sm c (sm (-𝟙) pe)) = -𝟙 := by
    rw [h_sm_left,h_sm_right,h_sm_right,h_pe,sk,cjN,cj1]
    refine Eq.trans ?_ sq
    fring [pe]
  unfold compactPoint po
  dsimp only
  rw [eq,addN,mul_zero]

theorem preserve (sq : c*c = -𝟙) (sk : c† = -c) (x y : Pt F) :
    compactPoint (sm c x) (sm c y) = compactPoint x y := by
  have eq : c*c† = 𝟙 := by rw [sk,mul_neg,sq,neg_neg]
  unfold compactPoint
  rw [h_sm_left,h_sm_right,← mulA c,eq,one_mul]

/-- Test an arbitrary direction map against the actual cubic table. -/
def Compatible (d : Pt F → Pt F) : Prop :=
  (∀ v w x, compact (d v) (boost w x) = boost v (compact (d w) x)) ∧
  (∀ v w, compactPoint (d v) (d w) = compactPoint v w)

theorem exact_iff (d : Pt F → Pt F) :
    Compatible d ↔ ∃ c : F, c*c = -𝟙 ∧ c† = -c ∧ ∀ v, d v = sm c v := by
  constructor
  · rintro ⟨mixed,keep⟩
    obtain ⟨a,sk,all⟩ := (shift_iff d).mp mixed
    refine ⟨a,(one_label sk).mp ?_,sk,all⟩
    rw [← all,← all,keep]
    have p : h (pe : Pt F) (sm (-𝟙) pe) = -𝟙 := by fring [h,sm,pe]
    unfold compactPoint po
    dsimp only
    rw [p,addN,mul_zero]
  rintro ⟨a,sq,sk,all⟩
  refine ⟨(shift_iff d).mpr ⟨a,sk,all⟩,?_⟩
  intro v w
  rw [all,all]
  exact preserve sq sk v w

theorem products (d : Pt F → Pt F) :
    Compatible d ↔ (∀ v w x, compact (d v) (boost w x) = boost v (compact (d w) x)) ∧
      ∀ v w x, compact (d v) (compact (d w) x) = act (-𝟙) (boost v (boost w x)) :=
  (exact_iff d).trans (products_iff d).symm

theorem central_operator (d : Pt F → Pt F) (good : Compatible d) :
    ∃ J : P3 F → P3 F, (∀ x, J (J x) = act (-𝟙) x) ∧
      (∀ v x, J (boost v x) = boost v (J x)) ∧
      (∀ v x, compact (d v) x = J (boost v x)) ∧
      ∀ x y, hh (J x) y = -(hh x (J y)) := by
  obtain ⟨a,sq,sk,all⟩ := (exact_iff d).mp good
  refine ⟨act a,fun x => by rw [act_twice,sq],fun v x => (commute _ v x).symm,?_,?_⟩
  · intro v x
    rw [all,dual_rotation sk]
  intro x y
  have left : hh (act a x) y = a*hh x y := by fring [hh,act,sm]
  have right : hh x (act a y) = a†*hh x y := by fring [hh,act,sm]
  rw [left,right,sk,neg_mul,neg_neg]

theorem central_converse (J : P3 F → P3 F)
    (square : ∀ x, J (J x) = act (-𝟙) x)
    (comm : ∀ v x, J (boost v x) = boost v (J x))
    (skew : ∀ x y, hh (J x) y = -(hh x (J y))) :
    ∃ d : Pt F → Pt F, Compatible d ∧ ∀ v x, compact (d v) x = J (boost v x) := by
  obtain ⟨a,ha⟩ := scalar_of_commute J comm
  have all (x) : J x = act a x := ha x
  let e : P3 F := (𝟙,po)
  have s := square e
  rw [all,all,act_twice] at s
  have sq : (a*a)*𝟙 = -𝟙*𝟙 := congrArg Prod.fst s
  rw [mul1,mul1] at sq
  have sk := skew e e
  rw [all] at sk
  have h₁ : hh (act a e) e = a := by unfold e; fring [hh,act,sm,po]
  have h₂ : hh e (act a e) = a† := by unfold e; fring [hh,act,sm,po]
  rw [h₁,h₂] at sk
  have eq : a† = -a := (neg_neg _).symm.trans (congrArg Neg.neg sk.symm)
  exact ⟨sm a,(exact_iff _).mpr ⟨a,sq,eq,fun _ => rfl⟩,
    fun v x => (dual_rotation eq v x).trans (all _).symm⟩

#print axioms one_label
#print axioms preserve
#print axioms Compatible
#print axioms exact_iff
#print axioms products
#print axioms central_operator
#print axioms central_converse
end Concise.ClaudeModel.CycleForms
