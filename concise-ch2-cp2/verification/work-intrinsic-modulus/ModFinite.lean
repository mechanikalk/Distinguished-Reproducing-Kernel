import ModPlane

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.Modulus
open ClaudeModel ClaudeModel.Fld ClaudeModel.CycleForms PhaseGrowth
variable {F : Type} [Fld F]

/-- Only the first component is tested for skewness and commutation.
    Each direction may be reached by a different self-adjoint signed
    isometry. Neither linearity nor normalization of J is supplied. -/
def FiniteTest (J : P3 F → P3 F) :=
  let E : P3 F := (𝟙,po)
  (∀ x, (J x).1 = -(hh x (J E))) ∧
  ∀ v : Pt F, ∃ B : P3 F → P3 F, (B E).2 = v ∧
    (∀ x y, hh (B x) y = hh x (B y)) ∧
    (∀ x y, hhMinus (B x) (B y) = hhMinus x y) ∧
    ∀ x, (J (B x)).1 = (B (J x)).1

theorem time_read (x : P3 F) : hh x (𝟙,po) = x.1 := by fring [hh,po]

theorem split_read (x y : P3 F) : hh x y = x.1*y.1† + h x.2 y.2 := by
  fring [hh,h]

theorem skew_zero {a : F} (s : a = -a) : a = 𝟘 := by
  apply mul_cancel two_ne
  calc
    two*a = a+a := by fring [two]
    _ = 𝟘 := (congrArg (fun z => a+z) s).trans (addN a)
    _ = _ := (mul_zero _).symm

/-- Test the direction given by the spatial part of J E itself.
    Commutation and skewness at E force that spatial norm to vanish. -/
theorem finite_axis {J : P3 F → P3 F} (test : FiniteTest J) :
    let E : P3 F := (𝟙,po)
    (J E).1† = -(J E).1 ∧ (J E).2 = po := by
  intro E
  obtain ⟨sk,all⟩ := test
  have axis : hh E (J E) = (J E).1† := by unfold E; fring [hh,po]
  have eq : (J E).1 = -(J E).1† := (sk E).trans (congrArg Neg.neg axis)
  have star := (neg_neg _).symm.trans (congrArg Neg.neg eq.symm)
  refine ⟨star,?_⟩
  obtain ⟨B,image,self,_,comm⟩ := all (J E).2
  change (B E).2 = _ at image
  have fa : (B E).1† = (B E).1 := by
    have first : hh E (B E) = (B E).1† := by unfold E; fring [hh,po]
    exact first.symm.trans ((self E E).symm.trans (time_read _))
  have rel : hh (J E) (B E) = -hh (B E) (J E) := by
    exact (self _ E).symm.trans ((time_read _).trans ((comm E).symm.trans (sk _)))
  rw [split_read,split_read,fa,star,image,mul_neg,neg_add_distrib,neg_neg,
      mulC (J E).1] at rel
  have z := skew_zero (add_cancel rel)
  obtain ⟨l,r⟩ := Fld.aniso _ _ z
  exact Prod.ext l r

theorem finite_scalar {J : P3 F → P3 F} (test : FiniteTest J) :
    ∃ c : F, c† = -c ∧ ∀ x, J x = act c x := by
  let E : P3 F := (𝟙,po)
  let c := (J E).1
  obtain ⟨fc,zero⟩ := finite_axis test
  change c†= -c at fc
  obtain ⟨sk,all⟩ := test
  have time (x : P3 F) : (J x).1 = c*x.1 := by
    have eq : J E = (c,po) := Prod.ext rfl zero
    calc
      _ = -hh x (J E) := sk x
      _ = c*x.1 := by
        rw [eq,split_read]
        change -(x.1*c† + h x.2 po) = _
        rw [fc]
        fring [h,po]
  refine ⟨c,fc,fun x => Prod.ext (time x) ?_⟩
  have read (v : Pt F) : h (J x).2 v = c*h x.2 v := by
    obtain ⟨B,image,self,_,comm⟩ := all v
    have eq : hh (J x) (B E) = c*hh x (B E) := by
      rw [← self,← self,time_read,time_read,← comm,time]
    rw [split_read,split_read,time,image,mulD,← mulA c] at eq
    exact add_cancel eq
  have l := read pe
  have r := read pf
  rw [h_pe,h_pe] at l
  rw [h_pf,h_pf] at r
  exact Prod.ext l r

#print axioms FiniteTest
#print axioms time_read
#print axioms split_read
#print axioms skew_zero
#print axioms finite_axis
#print axioms finite_scalar
end Concise.FieldModel.Modulus
