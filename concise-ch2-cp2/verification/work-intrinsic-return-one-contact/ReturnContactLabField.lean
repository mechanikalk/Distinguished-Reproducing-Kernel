import HamiltonSelect
import OrderLine
import ReturnTransverseLabField

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 18000
namespace Concise.ThreeField
open Concise.ClaudeModel Concise.ClaudeModel.Fld
open Concise.FieldModel.Euclid

theorem complex_root (x : Complex) : ∃ y : Complex, y*y=x := by
  rcases Fld.dec x.im 𝟘 with z|nz
  · rcases total x.re with ⟨p,h⟩|⟨p,h⟩
    · refine ⟨⟨p,𝟘⟩,?_⟩
      change Cplx.times _ _ = x
      apply Cplx.ext <;> dsimp only [Cplx.times]
      · rw [h]; fring
      rw [z]; fring
    refine ⟨⟨𝟘,p⟩,?_⟩
    change Cplx.times _ _ = x
    apply Cplx.ext <;> dsimp only [Cplx.times]
    · rw [h]; fring
    rw [z]; fring
  obtain ⟨n,s⟩ := Cplx.norm_as_square stable x
  obtain ⟨r,q,hr,hq⟩ := Hamilton.choose_norm stable total (a:=x.re) nz s
  have eq : r*r=x.re*x.re+x.im*x.im := hr.trans s
  refine ⟨⟨q*(x.re+r),q*x.im⟩,?_⟩
  change Cplx.times _ _ = x
  apply Cplx.ext <;> dsimp only [Cplx.times]
  · calc
      _ = q*q*((x.re+r)+(x.re+r))*x.re + q*q*(r*r + -(x.re*x.re+x.im*x.im)) := by fring
      _ = _ := by rw [hq,eq,addN]; fring
  calc
    _ = q*q*((x.re+r)+(x.re+r))*x.im := by fring
    _ = _ := by rw [hq,one_mul]

theorem complex_unit (x : Complex) :
    ∃ q : Complex, q†=q ∧ (∀ y, q*y=y*q) ∧ q*q*(𝟙+x*x†)=𝟙 := by
  obtain ⟨u,w⟩ := Cplx.norm_as_square stable x
  obtain ⟨t,k⟩ := Hamilton.sum_pair stable 𝟙 u
  have live : t ≠ 𝟘 := by
    intro z
    exact Fld.one_ne_zero (Cplx.sum_zero stable 𝟙 u (k.symm.trans (by rw [z,mul_zero]))).1
  rw [mul1,w] at k
  let b := Fld.inv t
  refine ⟨⟨b,𝟘⟩,?_,fun _ => mulC _ _,?_⟩
  · change Cplx.bar _ = _
    exact Cplx.ext rfl neg_zero
  have v : x*x† = Cplx.ofReal (Cplx.norm x) := Cplx.norm_eq x
  rw [v]
  change Cplx.times (Cplx.times _ _) (Cplx.plus (Cplx.ofReal 𝟙) _) = Cplx.ofReal 𝟙
  apply Cplx.ext <;> dsimp only [Cplx.times,Cplx.plus,Cplx.ofReal]
  · calc
      _ = (b*b)*(𝟙+Cplx.norm x) := by fring
      _ = _ := Hamilton.inverse_square k live
  fring

instance three_skew : TransverseLab.Skew Complex where
  zero := 𝟘
  one := 𝟙
  add := Fld.add
  mul := Fld.mul
  neg := Fld.neg
  inv := Fld.inv
  conj := Fld.conj
  add_assoc := addA
  add_comm := addC
  add_zero := add0
  add_neg := addN
  mul_assoc := mulA
  one_mul := one_mul
  mul_one := mul1
  mul_add := mulD
  add_mul := add_mul
  inv_mul := fun _ nz => (mulC _ _).trans (mulI nz)
  mul_inv := fun _ => mulI
  conj_add := cjA
  conj_mul := fun a b => (cjM a b).trans (mulC _ _)
  conj_conj := cjJ
  one_ne_zero := Fld.one_ne_zero
  dec := Fld.dec
  normal := fun _ => mulC _ _
  normalize := complex_unit
  roots := complex_root

theorem three_comm (a b : Complex) :
    TransverseLab.Skew.mul a b = TransverseLab.Skew.mul b a := mulC _ _

theorem three_phase : ∃ i : Complex, i ≠ TransverseLab.Skew.conj i := by
  obtain ⟨i,_,_,ne⟩ := phase
  exact ⟨i,fun e => ne e.symm⟩

#print axioms complex_root
#print axioms complex_unit
#print axioms three_skew
#print axioms three_comm
#print axioms three_phase
end Concise.ThreeField

