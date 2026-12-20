import ThermalSpreadSkipped
import ThermalPoolTie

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

/-- A proper weighted mean of the two spreads. -/
def SpreadMean (Q : X → X → Prop) (e o t s q : X) : Prop :=
  ∃ u v, ro_positive Q e o u ∧ ro_positive Q e o v ∧
    IntrinsicSum Q u v e ∧ CutMoment Q e o t s u v q

/-- The two differences at an interior reading supply the unique
    unit fractions. No numerical parameterization of the interval
    is needed. -/
theorem thermal_spread_mean (w : rw_marked Q e o f M D P)
    (ns : ro_real_square Q e o s) (st : ro_less Q e o s t) :
    (SpreadMean Q e o t s q ↔ ro_less Q e o s q ∧ ro_less Q e o q t) ∧
    ∀ u v, IntrinsicSum Q u v e → CutMoment Q e o t s u v q →
      ∀ a b, IntrinsicSum Q a b e → (CutMoment Q e o t s a b q ↔ SameRow Q a u ∧ SameRow Q b v) := by
  have rs := am_star_axis w (ro_self w ns)
  constructor
  · constructor
    · rintro ⟨u,v,pu,pv,uv,avg⟩
      exact thermal_spread_between w rs st pu pv uv avg
    rintro ⟨⟨d,pd,sd⟩,⟨g,pg,qg⟩⟩
    obtain ⟨h,dg⟩ := (an_group w).reversible.toProbeSum.total d g
    obtain ⟨u,v,pu,pv,uv,hu,_,_⟩ := thermal_pool_fractions w pd pg dg
    have sh := az_rotate w sd dg qg
    obtain ⟨i,j,sv,tu,ij⟩ := (thermal_moment_reduce w (an_swap w uv) sh
      (am_one_right w rs) hu).mpr sd
    exact ⟨u,v,pu,pv,uv,j,i,tu,sv,an_swap w ij⟩
  rintro u v uv ⟨i,j,tu,sv,ij⟩ a b ab
  have flip : ∀ {x y}, CutMoment Q e o t s x y q ↔ CutMoment Q e o s t y x q := by
    intro x y
    constructor
    · rintro ⟨l,k,tx,sy,lk⟩
      exact ⟨k,l,sy,tx,an_swap w lk⟩
    rintro ⟨k,l,sy,tx,kl⟩
    exact ⟨l,k,tx,sy,an_swap w kl⟩
  have test := thermal_moment_identifies w ns st (an_swap w uv)
    ⟨j,i,sv,tu,an_swap w ij⟩ (an_swap w ab)
  exact (flip.trans test).trans ⟨fun pair => ⟨pair.2,pair.1⟩,fun pair => ⟨pair.2,pair.1⟩⟩

#print axioms SpreadMean
#print axioms thermal_spread_mean
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
