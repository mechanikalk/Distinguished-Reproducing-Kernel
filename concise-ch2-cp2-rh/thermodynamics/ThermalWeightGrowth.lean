import ThermalWeightQuotient
import ThermalWeightPair

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- At fixed counts in the positive range both cumulative readings
    grow strictly with squared radius. All representatives are covered.
    The start may be the blank and neither endpoint is chosen by a fit. -/
theorem thermal_weight_growth (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ca : rc_count Q e o a) (cb : rc_count Q e o b) (nb : ¬ SameRow Q b o)
    (bd : IntrinsicSum Q b b d) (low : ro_less Q e o d a) :
    ∃ Y B Z, ModeReading Q e o K L a b Y B Z ∧
      (∀ x, ∃ y q R S V A F, WeightedStep Q e o K L a b x y q R S V ∧
        StepLoss Q e o R S Y B A F) ∧
      ∀ x z r s y q R S V A F i p T U W C J, ap_value Q e o x x r →
        ap_value Q e o z z s → ro_less Q e o r s →
        WeightedStep Q e o K L a b x y q R S V → StepLoss Q e o R S Y B A F →
        WeightedStep Q e o K L a b z i p T U W → StepLoss Q e o T U Y B C J →
        ro_less Q e o A C ∧ ro_less Q e o F J := by
  obtain ⟨r₀,s₀,n,j,m,i₀,k,l,Y,B,two,three,sa,bb,nn,jn,_,_,_,mk,jl,_,_,_,ky,lb,_,make,sign⟩ :=
    thermal_weight_pair w k' l' ca cb nb bd low
  obtain ⟨Z,bz⟩ := (an_group w).reversible.onto B Y
  have mode := (thermal_modes_iff w k' l' ca cb nb two three bb nn jn sa mk jl).mpr
    ⟨ky,lb,an_swap w bz⟩
  refine ⟨Y,B,Z,mode,?_,?_⟩
  · intro x
    obtain ⟨y,q,R,S,V,step⟩ := make x
    obtain ⟨A,F,loss,_⟩ := sign _ _ _ _ _ _ step
    exact ⟨y,q,R,S,V,A,F,step,loss⟩
  intro x z r s y q R S V A F i p T U W C J xx zz rs one first last endpt
  obtain ⟨pr,ps,nv,sv,u,y',q',R',S',V',nu,step,rr,ss⟩ :=
    thermal_weight_quotient w k' l' ca cb xx zz rs one last
  obtain ⟨A',F',mid,_,live,_⟩ := sign _ _ _ _ _ _ step
  obtain ⟨pp,pf⟩ := live nu
  obtain ⟨C',J',v₁,v₂,v₃,g,dp,jq,cq,mn,ag,fl,prod⟩ :=
    thermal_loss_product w sv rr ss first mid
  have pg := ro_rise w (ro_product w nv pf.1 jq) (ro_times w pr pp dp) (an_swap w mn)
  have result := endpt
  obtain ⟨_,_,_,ty,ub,_⟩ := result
  obtain ⟨_,_,_,only⟩ := thermal_step_loss w (ad_axis w ty) (ad_axis w ub) Y B
  obtain ⟨c',j'⟩ := only _ _ prod
  obtain ⟨c,j⟩ := only _ _ endpt
  exact ⟨⟨g,pg,(ag_rows w am_refl am_refl (am_trans c' (am_rev c))).mp ag⟩,
    ⟨v₃,ro_times w ps pf cq,(ag_rows w am_refl am_refl (am_trans j' (am_rev j))).mp fl⟩⟩

#print axioms thermal_weight_growth
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
