import RHPolarSelection
import ThermalLocal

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

/-- Read the same exponent comparison as a comparison with the unit. -/
theorem thermal_ratio_unit (w : rw_marked Q e o f M D P)
    (ca : rc_count Q e o a) (cb : rc_count Q e o b)
    (na : ¬ SameRow Q a o) (nb : ¬ SameRow Q b o) (bb : IntrinsicSum Q b b n) :
    ∃ T h, ro_positive Q e o T ∧ am_mul Q e o a T b ∧
      (∀ t, am_mul Q e o a t b ↔ SameRow Q t T) ∧ IntrinsicSum Q T T h ∧
      (SameRow Q a n ↔ SameRow Q h e) ∧
      (ro_less Q e o n a ↔ ro_less Q e o h e) ∧
      (ro_less Q e o a n ↔ ro_less Q e o e h) := by
  have ra := am_star_axis w (rc_self w ca)
  have pa : ro_positive Q e o a := ⟨roc_nonnegative w ca,na⟩
  obtain ⟨T,ta⟩ := ap_divide w ra (am_star_axis w (rc_self w cb)) na
  have at' := aq_comm w ta ra
  have pt : ro_positive Q e o T :=
    ⟨ro_quot w pa.1 (roc_nonnegative w cb) na ta,fun z => nb ((am_zero w ta).mpr (.inl z))⟩
  obtain ⟨h,tt⟩ := (an_group w).reversible.toProbeSum.total T T
  obtain ⟨u,au,_⟩ := am_total w ra h
  have an := am_move w au am_refl am_refl ((an_group w).single (ag_distrib w tt at' at' au) bb)
  have ae := am_one_right w ra
  exact ⟨T,h,pt,at',fun t => ⟨fun at'' => (am_cancel w na at'' at').mpr am_refl,
    fun eq => am_move w at' am_refl (am_rev eq) am_refl⟩,tt,
    ⟨fun eq => (am_cancel w na an ae).mpr (am_rev eq),fun eq => am_rev ((am_cancel w na an ae).mp eq)⟩,
    (ro_dilate w pa an ae).symm,(ro_dilate w pa ae an).symm⟩

/-- One diagonal, two comparisons. At a non-origin point both
    readings agree at exactly the same ratio. No sum, decay test,
    equilibrium, or law for the choice of counts occurs here. -/
theorem thermal_exact (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o f : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result := K o o e ∧ ¬ SameRow Q e o ∧
      ∀ x, ∃ d q t m j, K x x d ∧ hs_read Q e o true e x e o q t ∧
        PlaneDet Q e o f (ChartMetric Q e o true x x) m ∧
        PlaneDet Q e o f (FirstResponse Q e o true x x) m ∧
        ResponseShell Q e o L d j ∧ am_mul Q e o m j q ∧
        (SameRow Q j o ↔ SameRow Q x o) ∧ (∃ p, Amplitude Q e o K x o p) ∧
        ∀ p, Amplitude Q e o K x o p → am_mul Q e o p p m ∧
        ∀ a b, rc_count Q e o a → rc_count Q e o b → ¬ SameRow Q a o → ¬ SameRow Q b o →
        ∃ T h n u v E C H, ro_positive Q e o T ∧ am_mul Q e o a T b ∧
          (∀ y, am_mul Q e o a y b ↔ SameRow Q y T) ∧ IntrinsicSum Q T T h ∧
          IntrinsicSum Q b b n ∧ rpow_at Q e o p a u ∧ rpow_at Q e o m b v ∧
          rpow_at Q e o j b E ∧ rpow_at Q e o q b C ∧ am_mul Q e o E u H ∧
          (SameRow Q x o → SameRow Q H o ∧ SameRow Q C o) ∧
          (¬ SameRow Q x o →
            (SameRow Q u v ↔ SameRow Q a n) ∧ (SameRow Q H C ↔ SameRow Q h e) ∧
            (ro_less Q e o u v ↔ ro_less Q e o h e) ∧ (ro_less Q e o H C ↔ ro_less Q e o h e) ∧
            (ro_less Q e o v u ↔ ro_less Q e o e h) ∧ (ro_less Q e o C H ↔ ro_less Q e o e h))
    result ∧ hs_member K L result := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,f,_,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  refine ⟨o,f,_,_,ra_origin w,sol,?_⟩
  intro result
  suffices out : result from ⟨out,(hs_member_rule sol _).mp out⟩
  refine ⟨(k' o o e).mpr (ac_unit w (ap_zero w o)).1,am_one_live w,?_⟩
  intro x
  obtain ⟨d,q,t,m,j,kd,read,mt,mr,curve,mj,zero,existsP,powers⟩ := thermal_local w k' l' x
  refine ⟨d,q,t,m,j,kd,read,mt,mr,curve,mj,zero,existsP,?_⟩
  intro p amp
  obtain ⟨sq,compare⟩ := powers p amp
  refine ⟨sq,?_⟩
  intro a b ca cb na nb
  obtain ⟨n,u,v,E,C,H,bb,pa,mb,jb,qb,eu,nulls,live⟩ := compare a b ca cb nb
  obtain ⟨T,h,pt,prod,single,tt,eq,lt,gt⟩ := thermal_ratio_unit w ca cb na nb bb
  refine ⟨T,h,n,u,v,E,C,H,pt,prod,single,tt,bb,pa,mb,jb,qb,eu,nulls,?_⟩
  intro nx
  obtain ⟨⟨uv,less,more⟩,same,below,above⟩ := live nx
  exact ⟨uv,same.trans eq,less.trans lt,below.trans lt,more.trans gt,above.trans gt⟩

#print axioms thermal_ratio_unit
#print axioms thermal_exact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
