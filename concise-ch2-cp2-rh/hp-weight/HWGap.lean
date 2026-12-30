import HVReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f r : X}
variable {α : Type} {I : α → Prop} {F : (α → X → Prop) → X → Prop}
variable {U N : (X × (α → X)) × (X × (α → X))}

/-- When the reading against a unit equals the state's own mass,
    the paired gap gives exactly the remainder of that unit. -/
theorem hw_gap (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (nn : HTPair Q e o F N N e) (un : HTPair Q e o F U N r)
    (uu : HTPair Q e o F U U r) :
    ∃ g, IntrinsicSum Q r g e ∧ ro_real_square Q e o g ∧
      (SameRow Q g o ↔ HKSame Q e o I U N) := by
  obtain ⟨_,_,left,right,_⟩ := id un
  obtain ⟨ua,na⟩ := hk_weights w left
  obtain ⟨ub,nb⟩ := hk_weights w right
  obtain ⟨t,nu⟩ := ht_pair_total (U:=N) (V:=U) w idx ⟨na,nb⟩ ⟨ua,ub⟩
  have tr := am_star_congr w (ht_pair_star w idx un nu) (ht_pair_star w idx uu uu) am_refl
  obtain ⟨_,_,g,diag,cross,gap,square,test⟩ := hk_pair_gap w idx uu nn un nu
  have tg := an_swap w (az_difference w gap diag cross)
  exact ⟨g,(ag_rows w tr am_refl am_refl).mp tg,square,test⟩

#print axioms hw_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
