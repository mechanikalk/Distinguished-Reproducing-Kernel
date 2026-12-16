import BalanceRate
import BalanceSkew

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.SectionBalance
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast ClaudeModel.SixPhase
variable {F : Type} [Fld F] {p q u v l m t w k : F} {a b c d x y z : F}

open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

open Probes (Entries)

/-- Loss of unitarity at the lower column is bounded by d times
    the interval width. -/
theorem slope_unit_error (pd : Cone d) (hl : Cone l) (gap : Cone (u + -l))
    (cap : Cone (𝟙 + -u)) (prod : d*(u*l)=𝟙) :
    Cone (𝟙 + -(d*(l*l))) ∧ Cone (𝟙 + -(𝟙 + -(d*(l*l)))) ∧
    Cone (d*(u + -l) + -(𝟙 + -(d*(l*l)))) := by
  have err : 𝟙 + -(d*(l*l)) = d*(l*(u + -l)) := by
    calc
      _ = d*(u*l) + -(d*(l*l)) := by rw [prod]
      _ = _ := by fring
  refine ⟨err.symm ▸ cone_prod pd (cone_prod hl gap),?_,?_⟩
  · rw [show 𝟙 + -(𝟙 + -(d*(l*l))) = d*(l*l) by fring]
    exact cone_prod pd (cone_prod hl hl)
  rw [err,show d*(u + -l) + -(d*(l*(u + -l))) = d*((𝟙 + -l)*(u + -l)) by fring]
  exact cone_prod pd (cone_prod (cone_chain cap gap) gap)

/-- The Lipschitz factor is the increment from the constant row
    to the diagonal of the unit, namely 2³−1. -/
theorem cubic_error (he : Cone a) (cap : Cone (𝟙 + -a)) (bound : Cone (b + -a)) :
    Cone (cu (𝟙+a) + -𝟙) ∧
    Cone ((cu two + -𝟙)*b + -(cu (𝟙+a) + -𝟙)) := by
  let w := 𝟙+a
  have hw := cone_join cone_one he
  have d : Cone (cu two + -(𝟙:F)) := by
    rw [show cu (two : F) + -𝟙 = (two*two+two)+𝟙 by fring [cu,two]]
    exact cone_join (cone_join (cone_prod cone_two cone_two) cone_two) cone_one
  have val : cu w + -𝟙 = (w*w+w+𝟙)*a := by unfold w; fring [cu]
  constructor
  · change Cone (cu w + -𝟙)
    rw [val]
    exact cone_prod (cone_join (cone_join (cone_prod hw hw) hw) cone_one) he
  apply cone_chain (b:=(cu two + -𝟙)*a)
  · rw [show (cu two + -𝟙)*b + -((cu two + -𝟙)*a)=(cu two + -𝟙)*(b + -a) by fring]
    exact cone_prod d bound
  change Cone ((cu two + -𝟙)*a + -(cu w + -𝟙))
  rw [val,show (cu two + -𝟙)*a + -((w*w+w+𝟙)*a)=
    ((𝟙 + -a)*(two+w+𝟙))*a by unfold w; fring [cu,two]]
  exact cone_prod (cone_prod cap (cone_join (cone_join cone_two hw) cone_one)) he

#print axioms slope_unit_error
#print axioms cubic_error
end Concise.FieldModel.SectionBalance
