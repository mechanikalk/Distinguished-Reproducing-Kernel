import RHPolarSelection
import ThermalDensityTest
import ThermalUnweighted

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

/-- At every unit and every point, the composition comparison,
    the matched ball metric and the full family of finite shell
    intervals select one radial density up to equality of rows.
    The comparison is per unit of measured quadrance. -/
theorem thermal_density_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result := ∃ r s u Y B k T A F i,
      IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧ IntrinsicSum Q e u o ∧
      am_mul Q e o s Y u ∧ am_mul Q e o r B u ∧
      ShellRow Q e o K L e k T A F i ∧ ro_positive Q e o i ∧ ¬SameRow Q e o ∧
      ∀ x,
        ∃ h t d c j q R, ShellRow Q e o K L x h t d c j ∧ hs_read Q e o true e x e o q t ∧
          am_mul Q e o h j R ∧ ro_real_square Q e o R ∧ (SameRow Q R o ↔ SameRow Q x o) ∧
          am_mul Q e o d q j ∧ am_mul Q e o t R j ∧ am_mul Q e o h h c ∧ am_mul Q e o h c d ∧
          (∃ z, am_mul Q e o c c z ∧ am_mul Q e o h d z ∧ IntrinsicSum Q d R z ∧ am_mul Q e o z q R) ∧
          (∃ y p v b, rball Q e o y ∧ ap_value Q e o y y q ∧ L y y d ∧
            ap_value Q e o v v e ∧ ap_value Q e o v y o ∧
            TangentPair Q e o false y y y y p ∧ TangentPair Q e o false y y v v h ∧
            CurvatureTensor Q e o false y y y y v v b ∧ IntrinsicSum Q j b o ∧
            am_mul Q e o h p j ∧ am_mul Q e o c p R ∧
            ∀ l, am_mul Q e o t l h ↔ SameRow Q l c) ∧
          (∀ a, (∃ l J, am_mul Q e o t a l ∧ ShellOrders Q e o d c l A F i J) ↔ SameRow Q a R) ∧
          (∀ a, ro_real_square Q e o a →
            (ro_less Q e o R a ↔ ∃ H v, ShellSecant Q e o K L Y B h H v ∧ ro_less Q e o v a) ∧
            (ro_less Q e o a R ↔ ∃ H v, ShellSecant Q e o K L Y B H h v ∧ ro_less Q e o a v) ∧
            (SameRow Q a R ↔
              (∀ H v, ShellSecant Q e o K L Y B h H v → ro_less Q e o a v) ∧
              (∀ H v, ShellSecant Q e o K L Y B H h v → ro_less Q e o v a))) ∧
          (∃ H v, ShellSecant Q e o K L Y B h H v ∧ ro_less Q e o R v) ∧
          (¬SameRow Q x o → ∃ H v, ShellSecant Q e o K L Y B H h v ∧
            ro_less Q e o j v ∧ ro_less Q e o v R)
    result ∧ hs_member K L result := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,f,_,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  refine ⟨o,_,_,ra_origin w,sol,?_⟩
  intro result
  suffices out : result from ⟨out,(hs_member_rule sol _).mp out⟩
  obtain ⟨r,s,_,_,_,_,_,u,Y,B,two,three,_,_,_,_,_,_,_,_,_,eu,sy,rb,_⟩ :=
    thermal_raw_pair w k' l'
  obtain ⟨k,T,A,F,i,ref,pi,_⟩ := thermal_calibrate w k' l'
  exact ⟨r,s,u,Y,B,k,T,A,F,i,two,three,eu,sy,rb,ref,pi,am_one_live w,
    thermal_density_test w k' l' two three eu sy rb ref pi.2⟩

#print axioms thermal_density_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
