import ReturnGridSign
set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000

namespace Concise.FiniteGrid
open ClaudeModel ClaudeModel.Fld
variable {F : Type} [Fld F]


def depth (x y z : F) := x+y+z
def bias (a b c : F) := a+b+b+ -c
def point (x y z : F) : Pt F :=
  ((x+z) * Fld.inv (depth x y z), (y+z+z) * Fld.inv (depth x y z))
def line (a b c : F) : Pt F :=
  (((a+c+ -b+ -b)*Fld.inv (bias a b c))†, ((-a+c)*Fld.inv (bias a b c))†)

/-- The projective chart sends (x,y,z) to (x+z,y+2z,x+y+z).  Its dual
puts a line in polar form, where its constant term is normalized to one. -/
theorem projection {x y z a b c : F}
    (p : depth x y z ≠ 𝟘) (l : bias a b c ≠ 𝟘) :
    Q (point x y z) (line a b c) ↔ a*x+b*y+c*z = 𝟘 := by
  let u := depth x y z
  let v := bias a b c
  have h₁ := mulI p
  have h₂ := mulI l
  have scale : u*v*value (point x y z) (line a b c) =
      (𝟙+𝟙)*(a*x+b*y+c*z) := by
    obtain ⟨i,hi,ei⟩ : ∃ i, u*i=𝟙 ∧ Fld.inv u=i := ⟨_,h₁,rfl⟩
    obtain ⟨j,hj,ej⟩ : ∃ j, v*j=𝟙 ∧ Fld.inv v=j := ⟨_,h₂,rfl⟩
    change u*v*value ((x+z)*Fld.inv u,(y+z+z)*Fld.inv u)
        (((a+c+ -b+ -b)*Fld.inv v)†,((-a+c)*Fld.inv v)†) = _
    rw [ei,ej]
    calc
      _ = ((x+z)*(a+c+ -b+ -b)+(y+z+z)*(-a+c))*(u*i)*(v*j)+u*v := by fring [value,h]
      _ = _ := by rw [hi,hj,mul1,mul1]; unfold u v; fring [depth,bias]
  apply (incident _ _).trans
  constructor
  · intro e
    apply mul_cancel pos2.2
    rw [← scale,e,mul_zero,mul_zero]
  · intro e
    apply mul_cancel (mul_ne p l)
    rw [scale,e,mul_zero,mul_zero]

theorem avoid {a b : F} (ne : a ≠ b) : b + -a ≠ 𝟘 := by
  intro e
  exact ne (neg_inj (neg_unique e))

theorem fin {x y : F} (a : NN x) (b : NN y) : depth x y 𝟙 ≠ 𝟘 := by
  unfold depth
  rw [addC]
  exact (pos_add pos1 (nn_add a b)).2

#print axioms depth
#print axioms bias
#print axioms point
#print axioms line
#print axioms projection
#print axioms avoid
#print axioms fin
end Concise.FiniteGrid
