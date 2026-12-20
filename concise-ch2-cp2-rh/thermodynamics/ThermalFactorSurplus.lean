import ThermalRadialOrder
import ThermalFactorStep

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

/-- A closed region for two measured readings, expressed by
    nonnegative increments. The last comparison means d ≤ N+1. -/
def FactorSurplus (Q : X → X → Prop) (e o A B : X) : Prop :=
  ∃ d N l a, FactorDifferences Q e A B d N l ∧ ro_real_square Q e o d ∧
    RadialLe Q e o e N ∧ IntrinsicSum Q N e a ∧ RadialLe Q e o d a

/-- The measured unit supplies the exact correction. With 1+g=2N,
    we have A+g=l and xA+g ≤ x l since x itself is a form diagonal. -/
theorem thermal_factor_correction (w : rw_marked Q e o f M D P)
    (ed : IntrinsicSum Q e d A) (dt : IntrinsicSum Q d t l)
    (eg : IntrinsicSum Q e g t) (ng : ro_real_square Q e o g)
    (hx : ∃ y, hs_pair Q e o true e y e y x)
    (xp : am_mul Q e o x A p) (xq : am_mul Q e o x l q) :
    ∃ c, IntrinsicSum Q g p c ∧ RadialLe Q e o c q := by
  have al := thermal_regroup w (an_swap w ed) eg dt
  obtain ⟨z,xg,_⟩ := am_total w (ad_axis w xp) g
  obtain ⟨b,eb,nb⟩ := (shell_compact_range w).mp hx
  have rg := am_star_axis w (ro_self w ng)
  have gz := thermal_le_scale w ng ⟨b,nb,eb⟩ (am_one_right w rg) (aq_comm w xg rg)
  obtain ⟨c,gp⟩ := (an_group w).reversible.toProbeSum.total g p
  exact ⟨c,gp,thermal_le_add w gz (thermal_le_same w am_refl) gp
    (an_swap w (ag_distrib w al xp xg xq))⟩

/-- Once d ≤ 3N and N ≥ 1, appending a form diagonal gives d' ≤ N'+1.
    Both increments are updated by the same measured x. -/
theorem thermal_factor_enter (w : rw_marked Q e o f M D P)
    (old : FactorDifferences Q e A B d N l) (nd : ro_real_square Q e o d)
    (en : RadialLe Q e o e N)
    (small : ∀ j k, IntrinsicSum Q N N j → IntrinsicSum Q N j k → RadialLe Q e o d k)
    (step : ShellFactor Q e o x u v) (ua : am_mul Q e o u A C)
    (vb : am_mul Q e o v B E) : FactorSurplus Q e o C E := by
  obtain ⟨p,q,h,m,k,xp,xq,dp,nq,new⟩ := thermal_factor_step w old step ua vb
  obtain ⟨ed,_,t,nn,dt⟩ := old
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨b,nb,eb⟩ := en
  have nN := ro_add w (ro_unit w).1 nb eb
  have nt := ro_add w nN nN nn
  have nx := (thermal_factor_axis w step.1).1.1
  have np := ro_product w nx (ro_add w (ro_unit w).1 nd ed) xp
  have nQ := ro_product w nx (ro_add w nd nt dt) xq
  obtain ⟨g,bn⟩ := add b N
  have eg := az_rotate w eb bn nn
  obtain ⟨c,gp,cq⟩ :=
    thermal_factor_correction w ed dt eg (ro_add w nb nN bn) step.1 xp xq
  obtain ⟨a,ne⟩ := add N e
  obtain ⟨i,ni⟩ := add N t
  have ag := thermal_regroup w ne eg ni
  obtain ⟨j,ip⟩ := add i p
  have ac := az_rotate w ag gp ip
  obtain ⟨z,me⟩ := add m e
  have aq := thermal_regroup w (an_swap w ne) nq (an_swap w me)
  have hj := thermal_le_add w (small t i nn ni) (thermal_le_same w am_refl) dp ip
  have jz := thermal_le_add w (thermal_le_same w am_refl) cq ac aq
  exact ⟨h,m,k,z,new,ro_add w nd np dp,
    thermal_le_trans w ⟨b,nb,eb⟩ ⟨q,nQ,nq⟩,me,thermal_le_trans w hj jz⟩

theorem thermal_factor_stays (w : rw_marked Q e o f M D P)
    (old : FactorSurplus Q e o A B)
    (step : ShellFactor Q e o x u v) (ua : am_mul Q e o u A C)
    (vb : am_mul Q e o v B E) : FactorSurplus Q e o C E := by
  obtain ⟨d,N,l,a,diff,nd,en,ne,da⟩ := old
  refine thermal_factor_enter w diff nd en ?_ step ua vb
  intro j k nn nj
  obtain ⟨b,nb,eb⟩ := en
  have nN := ro_add w (ro_unit w).1 nb eb
  have ej := thermal_le_trans w ⟨b,nb,eb⟩ ⟨N,nN,nn⟩
  exact thermal_le_trans w da (thermal_le_add w (thermal_le_same w am_refl) ej ne nj)

#print axioms FactorSurplus
#print axioms thermal_factor_correction
#print axioms thermal_factor_enter
#print axioms thermal_factor_stays
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
