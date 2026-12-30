import ThermalMassRatio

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

/-- Use the same radial interval operation on the quotient of the
    two *raw* products. Even its direct upper endpoint lies below the
    increase of the total squared radius. This compares raw entropy
    changes without assigning a logarithm to a subunit diagonal. -/
theorem thermal_mass_order (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (four : am_mul Q e o r r c) (nine : am_mul Q e o s s d)
    {a' b' A' F' Z' : X}
    (pf : ro_positive Q e o F) (ra : IntrinsicSum Q r a F) (ab : IntrinsicSum Q a b A)
    (ra' : IntrinsicSum Q r a' F') (ab' : IntrinsicSum Q a' b' A')
    (aa : ro_less Q e o a a') (bb : ro_less Q e o b b')
    (sf : am_mul Q e o s F x) (xc : IntrinsicSum Q x c l)
    (dz : am_mul Q e o d Z i) (li : am_mul Q e o l i e)
    (sf' : am_mul Q e o s F' y) (yc : IntrinsicSum Q y c n)
    (dv : am_mul Q e o d Z' j) (nj : am_mul Q e o n j e) :
    ro_less Q e o Z' Z ∧
    ∃ t q h u v, am_mul Q e o t Z' Z ∧ RadialCell Q e o t q h ∧
      IntrinsicSum Q F u F' ∧ IntrinsicSum Q A v A' ∧
      ro_positive Q e o h ∧ ro_less Q e o h u ∧ ro_less Q e o u v ∧
      ∀ i k, RadialBand Q e o t i k → ro_less Q e o i v := by
  obtain ⟨u,pu,au⟩ := aa
  obtain ⟨g,pg,bg⟩ := bb
  obtain ⟨v,ug⟩ := (an_group w).reversible.toProbeSum.total u g
  have av := raq_medial w au bg ab ug ab'
  have fu := thermal_regroup w ra au ra'
  obtain ⟨zz,t,q,h,_,tz,cell,ph,hu⟩ :=
    thermal_mass_ratio w two three four nine pf pu fu sf xc dz li sf' yc dv nj
  have uv : ro_less Q e o u v := ⟨g,pg,ug⟩
  exact ⟨zz,t,q,h,u,v,tz,cell,fu,av,ph,hu,uv,fun _ _ band =>
    thermal_le_lt w (thermal_band_overlap w band (thermal_band_point w cell)) (ro_trans w hu uv)⟩

#print axioms thermal_mass_order
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
