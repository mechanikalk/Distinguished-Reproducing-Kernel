import CycleForms

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.ClaudeModel.CycleForms
open Fld
variable {F : Type} [Fld F] {a b : F}

/-- A finite boost in the first coordinate plane. -/
def H (a b : F) (x : P3 F) : P3 F :=
  (a*x.1 + b*x.2.1, b*x.1 + a*x.2.1, x.2.2)

/-- A finite rotation in the same coordinate plane. -/
def U (a b : F) (x : P3 F) : P3 F :=
  (a*x.1 + -(b*x.2.1), b*x.1 + a*x.2.1, x.2.2)

def kkMinus (x y : P3 F) : F := cu (hhMinus x y)

theorem H_self (ha : a† = a) (hb : b† = b) (x y : P3 F) :
    hh (H a b x) y = hh x (H a b y) := by
  have adj : hh (H a b x) y = hh x (H a† b† y) := by
    dsimp only [hh,H]
    fring
  rw [ha,hb] at adj
  exact adj

theorem H_adjoint_minus (ha : a† = a) (hb : b† = b) (x y : P3 F) :
    hhMinus (H a b x) y = hhMinus x (H a (-b) y) := by
  have adj : hhMinus (H a b x) y = hhMinus x (H a† (-b†) y) := by
    dsimp only [hhMinus,H]
    fring
  rw [ha,hb] at adj
  exact adj

theorem U_adjoint (ha : a† = a) (hb : b† = b) (x y : P3 F) :
    hh (U a b x) y = hh x (U a (-b) y) := by
  have adj : hh (U a b x) y = hh x (U a† (-b†) y) := by
    dsimp only [hh,U]
    fring
  rw [ha,hb] at adj
  exact adj

theorem U_self_minus (ha : a† = a) (hb : b† = b) (x y : P3 F) :
    hhMinus (U a b x) y = hhMinus x (U a b y) := by
  have adj : hhMinus (U a b x) y = hhMinus x (U a† b† y) := by
    dsimp only [hhMinus,U]
    fring
  rw [ha,hb] at adj
  exact adj

theorem H_inverse (unit : a*a + -(b*b) = 𝟙) (x : P3 F) :
    H a (-b) (H a b x) = x := by
  apply Prod.ext
  · refine Eq.trans (b:=(a*a + -(b*b)) * x.1) ?_ (by rw [unit,one_mul])
    dsimp only [H]
    fring
  apply Prod.ext
  · refine Eq.trans (b:=(a*a + -(b*b)) * x.2.1) ?_ (by rw [unit,one_mul])
    dsimp only [H]
    fring
  exact rfl

theorem U_inverse (unit : a*a + b*b = 𝟙) (x : P3 F) :
    U a (-b) (U a b x) = x := by
  apply Prod.ext
  · refine Eq.trans (b:=(a*a + b*b) * x.1) ?_ (by rw [unit,one_mul])
    dsimp only [U]
    fring
  apply Prod.ext
  · refine Eq.trans (b:=(a*a + b*b) * x.2.1) ?_ (by rw [unit,one_mul])
    dsimp only [U]
    fring
  exact rfl

theorem H_preserves (ha : a† = a) (hb : b† = b) (unit : a*a + -(b*b) = 𝟙) (x y : P3 F) :
    hhMinus (H a b x) (H a b y) = hhMinus x y := by
  rw [H_adjoint_minus ha hb,H_inverse unit]

theorem U_preserves (ha : a† = a) (hb : b† = b) (unit : a*a + b*b = 𝟙) (x y : P3 F) :
    hh (U a b x) (U a b y) = hh x y := by
  rw [U_adjoint ha hb,U_inverse unit]

theorem H_cubic (ha : a† = a) (hb : b† = b) (unit : a*a + -(b*b) = 𝟙) (x y : P3 F) :
    kkMinus (H a b x) (H a b y) = kkMinus x y :=
  congrArg cu (H_preserves ha hb unit x y)

theorem U_cubic (ha : a† = a) (hb : b† = b) (unit : a*a + b*b = 𝟙) (x y : P3 F) :
    kk (U a b x) (U a b y) = kk x y :=
  congrArg cu (U_preserves ha hb unit x y)

/-- The scalar identities follow by testing only the first homogeneous axis. -/
theorem H_iff (ha : a† = a) (hb : b† = b) :
    (∀ x y, hhMinus (H a b x) (H a b y) = hhMinus x y) ↔ a*a + -(b*b) = 𝟙 := by
  refine ⟨?_,H_preserves ha hb⟩
  intro all
  have val := all (𝟙,𝟘,𝟘) (𝟙,𝟘,𝟘)
  have eq : a*a† + -(b*b†) = 𝟙 := by
    refine Eq.trans ?_ (Eq.trans val ?_) <;> dsimp only [H,hhMinus] <;> fring
  rw [ha,hb] at eq
  exact eq

theorem U_iff (ha : a† = a) (hb : b† = b) :
    (∀ x y, hh (U a b x) (U a b y) = hh x y) ↔ a*a + b*b = 𝟙 := by
  refine ⟨?_,U_preserves ha hb⟩
  intro all
  have val := all (𝟙,𝟘,𝟘) (𝟙,𝟘,𝟘)
  have eq : a*a† + b*b† = 𝟙 := by
    refine Eq.trans ?_ (Eq.trans val ?_) <;> dsimp only [U,hh] <;> fring
  rw [ha,hb] at eq
  exact eq

/-- The 3-4-5 triple gives an explicit boost moving the first axis.
    Its parameters and both invariances are derived in every model field. -/
theorem H_example (F : Type) [Fld F] :
    let a : F := (four + 𝟙) * Fld.inv three
    let b : F := four * Fld.inv three
    a† = a ∧ b† = b ∧ a*a + -(b*b) = 𝟙 ∧
    (H a b (𝟙,𝟘,𝟘)).2.1 ≠ 𝟘 ∧
    (∀ x y, hhMinus (H a b x) (H a b y) = hhMinus x y) ∧
    ∀ x y, kkMinus (H a b x) (H a b y) = kkMinus x y := by
  intro a b
  have eq : (three : F) * Fld.inv three = 𝟙 := mulI three_ne
  have inv := self_conj_inv (by fring [three]) eq
  have real : (four : F)† = four := by fring [four,two]
  have ha : a† = a := by unfold a; rw [cjM,cjA,real,cj1,inv]
  have hb : b† = b := by unfold b; rw [cjM,real,inv]
  have triple (z : F) :
      (four + 𝟙)*z*((four + 𝟙)*z) + -(four*z*(four*z)) = three*z*(three*z) := by
    fring [four,two,three]
  have unit : a*a + -(b*b) = 𝟙 := by
    unfold a b
    rw [triple,eq,mul1]
  refine ⟨ha,hb,unit,?_,H_preserves ha hb unit,H_cubic ha hb unit⟩
  have ni : Fld.inv (three : F) ≠ 𝟘 := by
    intro zero
    rw [zero,mul_zero] at eq
    exact Fld.one_ne_zero eq.symm
  change b*𝟙 + a*𝟘 ≠ 𝟘
  rw [mul1,mul_zero,add0]
  exact mul_ne (mul_ne two_ne two_ne) ni

theorem U_example (F : Type) [Fld F] :
    let a : F := 𝟘
    let b : F := 𝟙
    (U a b (𝟙,𝟘,𝟘)).2.1 ≠ 𝟘 ∧
    (∀ x y, hh (U a b x) (U a b y) = hh x y) ∧
    ∀ x y, kk (U a b x) (U a b y) = kk x y := by
  intro a b
  have unit : a*a + b*b = 𝟙 := by unfold a b; fring
  refine ⟨?_,U_preserves cj0 cj1 unit,U_cubic cj0 cj1 unit⟩
  change (𝟙 : F)*𝟙 + 𝟘*𝟘 ≠ 𝟘
  rw [mul1,mul_zero,add0]
  exact Fld.one_ne_zero

#print axioms H
#print axioms U
#print axioms kkMinus
#print axioms H_self
#print axioms H_adjoint_minus
#print axioms U_adjoint
#print axioms U_self_minus
#print axioms H_inverse
#print axioms U_inverse
#print axioms H_preserves
#print axioms U_preserves
#print axioms H_cubic
#print axioms U_cubic
#print axioms H_iff
#print axioms U_iff
#print axioms H_example
#print axioms U_example
end Concise.ClaudeModel.CycleForms
