import ThermalLossProduct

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

/-- The product of two different measured steps is itself measured
    at a shell whose diagonal is the product of the two diagonals. -/
theorem thermal_mixed_step (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (one : WeightedStep Q e o K L a b x y q R S V)
    (two : WeightedStep Q e o K L a b z i j r s v) :
    Aligned Q e R ∧ Aligned Q e S ∧ IntrinsicSum Q S V R ∧
    ∃ w' y' q' t u h d c g, K x x d ∧ K z z c ∧ K w' w' g ∧ am_mul Q e o d c g ∧
      WeightedStep Q e o K L a b w' y' q' t u h ∧ am_mul Q e o R r t ∧ am_mul Q e o S s u ∧
      IntrinsicSum Q u h t := by
  obtain ⟨h,t,d,c,g,H,T,E,C,J,p,U,w₁,rx,ry,px,uy,_,hb,tb,db,cb,pb,pa,ve,vc,vj⟩ := one
  obtain ⟨h',t',d',c',g',H',T',E',C',J',p',U',w₂,rz,ri,pz,ui,_,hb',tb',db',cb',pb',pa',ve',vc',_⟩ := two
  obtain ⟨w',h₃,t₃,d₃,c₃,g₃,rw',hh,tt,dd,cc,_,amp,_⟩ := thermal_step w k' l' rx rz
  obtain ⟨y',H₃,T₃,E₃,C₃,J₃,ry',HH,TT,EE,CC,_,amp',_⟩ := thermal_step w k' l' ry ri
  obtain ⟨p₃,pw⟩ := (thermal_amplitude w k' rw'.2.2.1).1
  obtain ⟨U₃,uy'⟩ := (thermal_amplitude w k' ry'.2.2.1).1
  obtain ⟨q',qt⟩ := ry'.2.1
  have pp := amp _ _ _ px pz pw
  have uu := amp' _ _ _ uy ui uy'
  obtain ⟨w₃,vv,_⟩ := am_total w (ad_axis w ve) w₂
  have rv := am_closed w vv (ad_axis w ve')
  obtain ⟨A,va,_⟩ := am_total w rv E₃
  obtain ⟨B,vb,_⟩ := am_total w rv C₃
  obtain ⟨F,vf,_⟩ := am_total w rv J₃
  have step : WeightedStep Q e o K L a b w' y' q' A B F :=
    ⟨h₃,t₃,d₃,c₃,g₃,H₃,T₃,E₃,C₃,J₃,p₃,U₃,w₃,rw',ry',pw,uy',qt,
      (rpow_product w hh hb hb').mpr HH,(rpow_product w tt tb tb').mpr TT,
      (rpow_product w dd db db').mpr EE,(rpow_product w cc cb cb').mpr CC,
      (rpow_product w pp pb pb').mpr uu,(rpow_product w pp pa pa').mpr vv,va,vb,vf⟩
  have sv := ag_distrib w (thermal_coefficients w k' l' ry).2.2.2 vc vj ve
  have bf := ag_distrib w (thermal_coefficients w k' l' ry').2.2.2 vb vf va
  exact ⟨am_closed w ve (ad_axis w EE),am_closed w vc (ad_axis w CC),sv,
    w',y',q',A,B,F,d,d',d₃,rx.2.2.1,rz.2.2.1,rw'.2.2.1,dd,step,
    aq_quad w vv EE ve ve' va,aq_quad w vv CC vc vc' vb,bf⟩

/-- Composition on the original steps, for every trial pair of
    totals. Composition alone does not select those totals. -/
theorem thermal_mixed_loss (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (one : WeightedStep Q e o K L a b x y q R S V)
    (two : WeightedStep Q e o K L a b z i j r s v) :
    (∀ Y B, ∃ A F, StepLoss Q e o R S Y B A F ∧
      ∀ c d, StepLoss Q e o R S Y B c d → SameRow Q c A ∧ SameRow Q d F) ∧
    ∃ w' y' q' t u h d c g, K x x d ∧ K z z c ∧ K w' w' g ∧ am_mul Q e o d c g ∧
      WeightedStep Q e o K L a b w' y' q' t u h ∧
      am_mul Q e o R r t ∧ am_mul Q e o S s u ∧ IntrinsicSum Q u h t ∧
      ∀ Y B A F p l, StepLoss Q e o R S Y B A F → StepLoss Q e o r s Y B p l →
        ∃ C G X₁ X₂ Z₁ H, am_mul Q e o R p X₁ ∧ am_mul Q e o V l X₂ ∧ am_mul Q e o S l Z₁ ∧
          IntrinsicSum Q X₁ X₂ H ∧ IntrinsicSum Q A H C ∧ IntrinsicSum Q F Z₁ G ∧
          StepLoss Q e o t u Y B C G := by
  obtain ⟨rr,rs,sv,w',y',q',t,u,h,d,c,g,kd,kc,kg,dc,step,rt,su,uh⟩ :=
    thermal_mixed_step w k' l' one two
  exact ⟨thermal_step_loss w rr rs,w',y',q',t,u,h,d,c,g,kd,kc,kg,dc,step,rt,su,uh,
    fun _ _ _ _ _ _ first second => thermal_loss_product w sv rt su first second⟩

#print axioms thermal_mixed_step
#print axioms thermal_mixed_loss
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
