import ReturnGridPattern
import ClaudePlane
set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000

namespace Concise.FiniteGrid
open ClaudeModel ClaudeModel.Fld
variable {F : Type} [Fld F]

variable {X Y x y z : Pt F}

def value (p l : Pt F) : F := h p l + 𝟙

def step (l z : Pt F) : Pt F := (l.1† + -z.1†, l.2† + -z.2†)

theorem incident (p l : Pt F) : Q p l ↔ value p l = 𝟘 := by
  unfold Q value
  rw [addC]
  exact ⟨fun h => h ▸ addN _,fun h => neg_unique h⟩

theorem difference (p l z : Pt F) : value p l =
    p.1 * (step l z).1 + p.2 * (step l z).2 + value p z := by
  fring [value,step,h]

theorem nonzero (a b : Pt F) (na : ¬ Q a b) : value a b ≠ 𝟘 :=
  fun t => na ((incident _ _).mpr t)

theorem determinant (hx : ¬ Q X x ∧ Q X y ∧ Q X z)
    (hy : Q Y x ∧ ¬ Q Y y ∧ Q Y z) : det (step x z) (step y z) ≠ 𝟘 := by
  have n : step x z ≠ po := by
    intro b
    have u := difference X x z
    rw [b,(incident _ _).mp hx.2.2] at u
    exact nonzero _ _ hx.1 (u.trans (by fring [po]))
  intro v
  obtain ⟨c,hc⟩ := dep n v
  have u := difference Y x z
  rw [(incident _ _).mp hy.1,(incident _ _).mp hy.2.2,add0] at u
  have w := difference Y y z
  rw [hc,(incident _ _).mp hy.2.2] at w
  apply nonzero _ _ hy.2.1
  exact w.trans (Eq.trans (b := c * (Y.1 * (step x z).1 + Y.2 * (step x z).2))
    (by fring [sm]) (by rw [← u, mul_zero]))

theorem basis (a b c : Pt F) (n : det a b ≠ 𝟘) :
    ∃ r s : F, c.1 = r*a.1 + s*b.1 ∧ c.2 = r*a.2 + s*b.2 := by
  obtain ⟨j,hj⟩ : ∃ j, det a b * j = 𝟙 := ⟨_,mulI n⟩
  refine ⟨det c b * j,det a c * j,?_,?_⟩
  · exact Eq.trans (b := c.1 * (det a b * j)) (by rw [hj,mul1]) (by fring [det])
  · exact Eq.trans (b := c.2 * (det a b * j)) (by rw [hj,mul1]) (by fring [det])

theorem equation (hx : ¬ Q X x ∧ Q X y ∧ Q X z)
    (hy : Q Y x ∧ ¬ Q Y y ∧ Q Y z) (l : Pt F) :
    ∃ a b c : F, ∀ p, value p l = a * value p x + b * value p y + c * value p z := by
  obtain ⟨a,b,k,j⟩ := basis _ _ (step l z) (determinant hx hy)
  refine ⟨a,b,𝟙 + -a + -b,fun p => ?_⟩
  rw [difference p l z,k,j,difference p x z,difference p y z]
  fring

#print axioms value
#print axioms step
#print axioms incident
#print axioms difference
#print axioms nonzero
#print axioms determinant
#print axioms basis
#print axioms equation
end Concise.FiniteGrid
