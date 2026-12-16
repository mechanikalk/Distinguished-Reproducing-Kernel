import ReturnGridBasis
set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000

namespace Concise.FiniteGrid
open ClaudeModel ClaudeModel.Fld
variable {F : Type} [Fld F]


def NN (x : F) : Prop := ∃ t : F, t*t†=x
def Pos (x : F) : Prop := NN x ∧ x ≠ 𝟘

theorem nn_add {a b : F} (x : NN a) (y : NN b) : NN (a+b) := by
  obtain ⟨r,rfl⟩ := x
  obtain ⟨s,rfl⟩ := y
  exact Fld.pyth r s

theorem pos_add {a b : F} (x : Pos a) (y : NN b) : Pos (a+b) := by
  refine ⟨nn_add x.1 y,?_⟩
  obtain ⟨⟨r,rfl⟩,n⟩ := x
  obtain ⟨s,rfl⟩ := y
  intro e
  have r0 := (Fld.aniso r s e).1
  exact n (by rw [r0,zero_mul])

theorem nn0 : NN (𝟘 : F) := ⟨𝟘,by fring⟩
theorem pos1 : Pos (𝟙 : F) := ⟨⟨𝟙,by fring⟩,Fld.one_ne_zero⟩
theorem pos2 : Pos ((𝟙 : F)+𝟙) := pos_add pos1 pos1.1

theorem admits_norm {r : F} (adj : r†=r) (cube : r*r*r=𝟙+𝟙) :
    NN r ∧ NN (r*r) := by
  have sq : NN (r*r) := ⟨r,by rw [adj]⟩
  obtain ⟨n,hn⟩ := (pos2 (F:=F)).1
  obtain ⟨j,hj⟩ : ∃ j, (𝟙+𝟙)*j=(𝟙 : F) := ⟨_,mulI pos2.2⟩
  have jstar : j†=j := by
    apply mul_cancel pos2.2
    have u := congrArg Fld.conj hj
    rw [cjM,cjA,cj1] at u
    exact u.trans hj.symm
  refine ⟨⟨n*(r*r*j),?_⟩,sq⟩
  rw [cjM n,cjM,cjM,jstar,adj]
  calc
    _ = (n*n†)*j*(r*r*r*j)*r := by fring
    _ = r := by rw [hn,cube,hj,one_mul,one_mul]

theorem not_two {r : F} (cube : r*r*r=𝟙+𝟙) : r ≠ 𝟙+𝟙 := by
  intro e
  rw [e] at cube
  have j : (𝟙+𝟙)*(𝟙+𝟙 : F) = 𝟙 := mul_cancel pos2.2
    ((mulA _ _ _).symm.trans (cube.trans (mul1 _).symm))
  have u : 𝟙+𝟙+𝟙 = (𝟘 : F) := by
    apply add_cancel (a := 𝟙)
    exact Eq.trans (b := (𝟙+𝟙)*(𝟙+𝟙 : F)) (by fring) (j.trans (add0 _).symm)
  exact (pos_add pos2 pos1.1).2 u

#print axioms NN
#print axioms Pos
#print axioms nn_add
#print axioms pos_add
#print axioms nn0
#print axioms pos1
#print axioms pos2
#print axioms admits_norm
#print axioms not_two
end Concise.FiniteGrid
