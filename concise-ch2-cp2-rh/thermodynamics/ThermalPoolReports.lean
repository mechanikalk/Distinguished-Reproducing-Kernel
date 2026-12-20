import ThermalPooledMasses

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

/-- Retain the total and use the same density on both pieces. -/
def PoolReports (Q : X → X → Prop) (e o u v a b c d : X) : Prop :=
  ∃ t g, IntrinsicSum Q a b t ∧ IntrinsicSum Q c d t ∧
    am_mul Q e o u g c ∧ am_mul Q e o v g d

/-- For fixed weights the report depends only on the total. -/
theorem thermal_pool_total (w : rw_marked Q e o f M D P)
    (ab : IntrinsicSum Q a b t) (xy : IntrinsicSum Q x y t) :
    PoolReports Q e o u v a b c d ↔ PoolReports Q e o u v x y c d := by
  constructor
  · rintro ⟨s,g,as',cs,uc,vd⟩
    exact ⟨s,g,(ag_rows w am_refl am_refl ((an_group w).single ab as')).mp xy,cs,uc,vd⟩
  rintro ⟨s,g,xs,cs,uc,vd⟩
  exact ⟨s,g,(ag_rows w am_refl am_refl ((an_group w).single xy xs)).mp ab,cs,uc,vd⟩

/-- A constant density survives precisely, including on a repeated report. -/
theorem thermal_pool_fixed (w : rw_marked Q e o f M D P)
    (pu : ro_positive Q e o u) (pv : ro_positive Q e o v)
    (ug : am_mul Q e o u g x) (vg : am_mul Q e o v g y) :
    PoolReports Q e o u v x y c d ↔ SameRow Q c x ∧ SameRow Q d y := by
  have total := (an_group w).reversible.toProbeSum.total
  constructor
  · rintro ⟨t,h,xy,cd,uh,vh⟩
    obtain ⟨W,uv⟩ := total u v
    have pw := ro_rise w pu.1 pv uv
    have axis := am_star_axis w (ro_self w pw.1)
    obtain ⟨i,wi,_⟩ := am_total w axis h
    obtain ⟨j,wj,_⟩ := am_total w axis g
    have it := (an_group w).single (ad_right w (an_group w) uv uh vh wi) cd
    have jt := (an_group w).single (ad_right w (an_group w) uv ug vg wj) xy
    have hg := (am_cancel w pw.2 wi wj).mpr (am_trans it (am_rev jt))
    exact ⟨am_congr w uh ug am_refl hg,am_congr w vh vg am_refl hg⟩
  rintro ⟨cx,dy⟩
  obtain ⟨t,xy⟩ := total x y
  exact ⟨t,g,xy,(ag_rows w cx dy am_refl).mpr xy,
    am_move w ug am_refl am_refl (am_rev cx),am_move w vg am_refl am_refl (am_rev dy)⟩

/-- Dependence on the total and agreement on constant densities
    jointly determine the output on these inputs. -/
theorem thermal_pool_forced (w : rw_marked Q e o f M D P)
    (pu : ro_positive Q e o u) (pv : ro_positive Q e o v)
    (ab : IntrinsicSum Q a b t) (xy : IntrinsicSum Q x y t)
    (ug : am_mul Q e o u g x) (vg : am_mul Q e o v g y) :
    (∀ c d, PoolReports Q e o u v a b c d ↔ SameRow Q c x ∧ SameRow Q d y) ∧
    ∀ R : X → X → X → X → Prop,
      (∀ a b i j m, IntrinsicSum Q a b m → IntrinsicSum Q i j m →
        ∀ c d, R a b c d ↔ R i j c d) →
      (∀ g i j, am_mul Q e o u g i → am_mul Q e o v g j →
        ∀ c d, R i j c d ↔ SameRow Q c i ∧ SameRow Q d j) →
      ∀ c d, R a b c d ↔ PoolReports Q e o u v a b c d := by
  have spec : ∀ c d, PoolReports Q e o u v a b c d ↔ SameRow Q c x ∧ SameRow Q d y :=
    fun _ _ => (thermal_pool_total w ab xy).trans (thermal_pool_fixed w pu pv ug vg)
  exact ⟨spec,fun _ forget fix c d => ((forget _ _ _ _ _ ab xy c d).trans
    (fix _ _ _ ug vg c d)).trans (spec c d).symm⟩

#print axioms PoolReports
#print axioms thermal_pool_total
#print axioms thermal_pool_fixed
#print axioms thermal_pool_forced
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
