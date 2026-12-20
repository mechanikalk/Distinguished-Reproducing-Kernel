import ParticleCensus
import RHCasimir
import ThermalCurveOrder
import RHPolarSelection

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- The same rows count projection reports, measure the paired
    shell and test the last coefficient in the radial flux equation.
    The critical comparison on the measured spread selects the unit
    shell. No spectral operator or list of particle types is assumed. -/
theorem particle_shell_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result :=
      rc_count Q e o e ∧ (¬ SameRow Q e o) ∧
      ∀ j, rc_count Q e o j →
        ∃ k c l x t q d u, IntrinsicSum Q j e k ∧ ProjectionCensus Q e o j k c ∧
          IntrinsicSum Q l e c ∧ ZLabel Q e o j l ∧ rc_count Q e o l ∧
          ap_value Q e o x x j ∧ ShellRow Q e o K L x k t d c u ∧
          hs_read Q e o true e x e o q t ∧ IntrinsicSum Q q t e ∧
          am_mul Q e o k k c ∧ am_mul Q e o k c d ∧ IntrinsicSum Q c u d ∧
          (Critical Q e o t ↔ SameRow Q j e) ∧ (SameRow Q l o ↔ SameRow Q j o) ∧
          (∀ A B, ProjectionCensus Q e o j A B ↔ SameRow Q A k ∧ SameRow Q B c) ∧
          ZFlux Q e o l j k e o ∧
          (∀ z a, ¬ SameRow Q a o →
            (ZFlux Q e o z j k a o ↔ IntrinsicSum Q z e c)) ∧
          (∀ z, IntrinsicSum Q z e c ↔ SameRow Q z l) ∧
          ∀ z a b, ¬ SameRow Q a o → ZFlux Q e o z j k a b →
            (SameRow Q b o ↔ SameRow Q z l)
    result ∧ hs_member K L result := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lp⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  refine ⟨o,_,_,ra_origin w,sol,?_⟩
  intro result
  suffices out : result from ⟨out,(hs_member_rule sol _).mp out⟩
  refine ⟨count_one w,am_one_live w,?_⟩
  intro j cj
  obtain ⟨k,c,l,jk,census,le,label,cl,rest⟩ := particle_census w cj
  obtain ⟨x,t,d,C,u,xx,row⟩ := thermal_curve_at w kc lp (roc_nonnegative w cj) (an_swap w jk)
  obtain ⟨_,kC,prod,add⟩ := thermal_coefficients w kc lp row
  have kk := zlabel_square w label jk le
  have eq := am_congr w kC kk am_refl am_refl
  obtain ⟨diag,⟨q,read⟩,kd,dt,resp⟩ := row
  have kc' := am_move w prod am_refl eq am_refl
  have cu := (ag_rows w eq am_refl am_refl).mp add
  obtain ⟨nk,qt,kt,kq⟩ := (zonal_coordinate (sign:=true) w xx am_refl (an_swap w jk)).mp read
  have pk := ro_rise w (roc_nonnegative w cj) (ro_unit w) jk
  have pt := inverse_positive w pk kt
  refine ⟨k,c,l,x,t,q,d,u,jk,census,le,label,cl,xx,
    ⟨diag,⟨q,read⟩,kd,am_move w dt am_refl am_refl eq,resp⟩,read,qt,kk,kc',cu,?_,?_,rest⟩
  · refine (line_at w (ro_self w pt.1)).trans ?_
    constructor
    · intro tt
      exact (am_cancel w nk kq kt).mp ((an_group w).cancel (an_swap w qt) tt am_refl)
    intro je
    exact (ag_rows w ((am_cancel w nk kq kt).mpr je) am_refl am_refl).mp qt
  obtain ⟨_,_,jm,mn,jn⟩ := label
  have nn := roc_live w (rc_succ cj jm) mn
  exact (am_zero w jn).trans ⟨fun either => either.resolve_right nn,Or.inl⟩

#print axioms particle_shell_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
