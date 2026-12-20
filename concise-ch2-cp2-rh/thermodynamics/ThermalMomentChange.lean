import ThermalCutMoment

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

/-- The change in a measured moment is the transferred mass times
    the difference of the endpoint readings. -/
def MomentChange (Q : X → X → Prop) (e o s t a b A B : X) : Prop :=
  ∃ m n h d g T, CutMoment Q e o s t a b m ∧ CutMoment Q e o s t A B n ∧
    IntrinsicSum Q s h t ∧ IntrinsicSum Q A d a ∧ IntrinsicSum Q b d B ∧
    am_mul Q e o h d g ∧ IntrinsicSum Q m g n ∧
    ro_positive Q e o h ∧ ro_positive Q e o d ∧ ro_positive Q e o g ∧ ro_less Q e o m n ∧
    IntrinsicSum Q a b T ∧ IntrinsicSum Q A B T ∧
    ∀ x y, IntrinsicSum Q x y T →
      (CutMoment Q e o s t x y m ↔ SameRow Q x a ∧ SameRow Q y b)

/-- A shift to the second interval raises every strictly increasing
    moment. The same reading detects any change at fixed total. -/
theorem thermal_moment_change (w : rw_marked Q e o f M D P)
    (ns : ro_real_square Q e o s) (lt : ro_less Q e o s t)
    (ab : IntrinsicSum Q a b T) (AB : IntrinsicSum Q A B T) (bB : ro_less Q e o b B) :
    MomentChange Q e o s t a b A B := by
  have order := lt
  obtain ⟨h,ph,sh⟩ := lt
  obtain ⟨d,pd,bd⟩ := bB
  have ad := az_difference w (an_swap w AB) (an_swap w ab) bd
  obtain ⟨C,sc,_⟩ := am_total w (am_star_axis w (ro_self w ns)) T
  obtain ⟨u,hb,_⟩ := am_total w (am_star_axis w (ro_self w ph.1)) b
  obtain ⟨v,hB,_⟩ := am_total w (ad_axis w hb) B
  obtain ⟨g,hd,_⟩ := am_total w (ad_axis w hb) d
  have pg := ro_times w ph pd hd
  have ug := ag_distrib w bd hb hd hB
  obtain ⟨m,cu⟩ := (an_group w).reversible.toProbeSum.total C u
  obtain ⟨n,cv⟩ := (an_group w).reversible.toProbeSum.total C v
  have mg := an_swap w (az_rotate w (an_swap w ug) (an_swap w cu) (an_swap w cv))
  have read := (thermal_moment_reduce w ab sh sc hb).mpr cu
  exact ⟨m,n,h,d,g,T,read,(thermal_moment_reduce w AB sh sc hB).mpr cv,
    sh,ad,bd,hd,mg,ph,pd,pg,⟨g,pg,mg⟩,ab,AB,
    fun _ _ xy => thermal_moment_identifies w ns order ab read xy⟩

#print axioms MomentChange
#print axioms thermal_moment_change
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
