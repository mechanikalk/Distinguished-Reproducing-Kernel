import ThermalRawPolynomial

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

/-- Recover signs after multiplication by a positive scalar. -/
theorem thermal_sign_factor (w : rw_marked Q e o f M D P)
    (px : ro_positive Q e o x) (xy : am_mul Q e o x y z) :
    (SameRow Q z o → SameRow Q y o) ∧ (ro_positive Q e o z → ro_positive Q e o y) := by
  refine ⟨fun zo => ((am_zero w xy).mp zo).resolve_left px.2,?_⟩
  intro pz
  obtain ⟨a,pa,xa,_⟩ := thermal_divide w px pz
  exact ro_pos_transfer w pa ((am_cancel w px.2 xa xy).mpr am_refl)

/-- Every measured shell has a unique pair of finite increments.
    Both signs follow from the two factorizations in squared radius. -/
theorem thermal_raw_shell (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (eu : IntrinsicSum Q e u o) (sy : am_mul Q e o s Y u) (rb : am_mul Q e o r B u)
    (row : ShellRow Q e o K L x h v d c j) :
    ∃ q A F, WeightedStep Q e o K L o e x x q d c j ∧ StepLoss Q e o d c Y B A F ∧
      (∀ a b, StepLoss Q e o d c Y B a b → SameRow Q a A ∧ SameRow Q b F) ∧
      (SameRow Q x o → SameRow Q A o ∧ SameRow Q F o) ∧
      (¬ SameRow Q x o → ro_positive Q e o A ∧ ro_positive Q e o F) ∧
      ∃ t p g b z i W, ap_value Q e o x x t ∧ IntrinsicSum Q e t h ∧
        am_mul Q e o r F p ∧ IntrinsicSum Q e p c ∧ am_mul Q e o s A g ∧
        IntrinsicSum Q F g j ∧ IntrinsicSum Q h e b ∧ IntrinsicSum Q h b z ∧
        am_mul Q e o b t p ∧ am_mul Q e o t t i ∧
        am_mul Q e o z i W ∧ am_mul Q e o r g W := by
  obtain ⟨q,step⟩ := thermal_unweighted w k' l' row
  obtain ⟨t,xx,_⟩ := ap_total w x x
  have et := (shell_equations (m:=o) w xx).1.mp row.1
  have ph := compact_positive w row.1
  obtain ⟨_,hh,hc,cj⟩ := thermal_coefficients w k' l' row
  obtain ⟨A,F,loss,single⟩ := thermal_step_loss w (ad_axis w row.2.2.2.1)
    (am_closed w hh (ad_axis w hh)) Y B
  obtain ⟨p,g,rf,ep,sa,fg⟩ := thermal_raw_equations w three eu sy rb cj loss
  obtain ⟨b,z,i,W,he,hb,bt,tt,zi,rg⟩ := thermal_raw_polynomial w ph two et hh hc cj rf ep fg
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  have ps := ro_rise w pr.1 (ro_unit w) three
  have pb := ro_rise w ph.1 (ro_unit w) he
  have pz := ro_rise w ph.1 pb hb
  obtain ⟨fz,pf⟩ := thermal_sign_factor w pr rf
  obtain ⟨gz,pg⟩ := thermal_sign_factor w pr rg
  obtain ⟨az,pa⟩ := thermal_sign_factor w ps sa
  refine ⟨q,A,F,step,loss,single,?_,?_,t,p,g,b,z,i,W,xx,et,rf,ep,sa,fg,he,hb,bt,tt,zi,rg⟩
  · intro xo
    have to' := (ah_anisotropic w xx).mpr xo
    have io := (am_zero w tt).mpr (.inl to')
    exact ⟨az (gz ((am_zero w zi).mpr (.inr io))),fz ((am_zero w bt).mpr (.inr to'))⟩
  intro nx
  have pt : ro_positive Q e o t := ⟨ro_diag w xx,fun zero => nx ((ah_anisotropic w xx).mp zero)⟩
  exact ⟨pa (pg (ro_times w pz (ro_times w pt pt tt) zi)),pf (ro_times w pb pt bt)⟩

/-- Splitting a shell interval in two preserves its total with
    exactly the transport measured by the two original faces. -/
theorem thermal_raw_join (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (row : ShellRow Q e o K L x h t d c j)
    (next : ShellRow Q e o K L y k v a b i) :
    ∃ z H T E C J, ShellRow Q e o K L z H T E C J ∧
      am_mul Q e o d a E ∧ am_mul Q e o c b C ∧
      ∀ Y B A F p q, StepLoss Q e o d c Y B A F → StepLoss Q e o a b Y B p q →
        ∃ G N m n l g, am_mul Q e o d p m ∧ am_mul Q e o j q n ∧ am_mul Q e o c q l ∧
          IntrinsicSum Q m n g ∧ IntrinsicSum Q A g G ∧ IntrinsicSum Q F l N ∧
          StepLoss Q e o E C Y B G N := by
  obtain ⟨z,H,T,E,C,J,rz,_,_,da,cb,_⟩ := thermal_step w k' l' row next
  exact ⟨z,H,T,E,C,J,rz,da,cb,fun _ _ _ _ _ _ first second =>
    thermal_loss_product w (thermal_coefficients w k' l' row).2.2.2 da cb first second⟩

#print axioms thermal_sign_factor
#print axioms thermal_raw_shell
#print axioms thermal_raw_join
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
