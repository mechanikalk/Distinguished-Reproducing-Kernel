import ThermalPairPass
import ThermalRetentionPeriod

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

/-- Every input radius is strictly surpassed along a positive
    passage. The first diagonal supplies the larger witness. -/
theorem thermal_pass_radii (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    {U' V' : X → Prop} (run : PairPass Q e o K L U' V') :
    ∀ x r, U' x → ap_value Q e o x x r →
      ∃ y s, V' y ∧ ap_value Q e o y y s ∧ ro_less Q e o r s := by
  have grow : ∀ (A' B' : X → Prop), (∀ z, PairedOutputs Q e o K L A' z ↔ B' z) →
      ∀ x r, A' x → ap_value Q e o x x r →
        ∃ y s, B' y ∧ ap_value Q e o y y s ∧ ro_less Q e o r s := by
    intro A' B' same x r ax xx
    obtain ⟨d,xd,_⟩ := (compact_entries w kc).2.2 x
    obtain ⟨_,hx,_,hh,hc⟩ := (hs_compact w).mp ((kc _ _ _).mp xd)
    obtain ⟨s,_,dd,rs,_⟩ := thermal_radius_step w xx
      ((shell_equations (m:=o) w xx).1.mp hx) hh hc
    exact ⟨d,s,(same d).mp (.inl ⟨x,x,ax,ax,xd⟩),dd,rs⟩
  refine run (fun B' => ∀ x r, U' x → ap_value Q e o x x r →
    ∃ y s, B' y ∧ ap_value Q e o y y s ∧ ro_less Q e o r s) (grow U') ?_
  intro A' B' prior same x r ux xx
  obtain ⟨y,s,ay,yy,rs⟩ := prior x r ux xx
  obtain ⟨z,t,bz,zz,st⟩ := grow A' B' same y s ay yy
  exact ⟨z,t,bz,zz,ro_trans w rs st⟩

/-- A blank splits and a smaller shell answers after every
    positive passage, including passages with no greatest input. -/
theorem thermal_pass_split (w : rw_marked Q e o f M D P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r)
    {U' V' : X → Prop} (run : PairPass Q e o K L U' V')
    (hit : BlankOn Q e o L U' q z) :
    SplitBlank Q e o L V' q ∧ ∃ a u, BlankOn Q e o L V' a u ∧ ro_less Q e o a q := by
  let R' := fun B' => SplitBlank Q e o L B' q ∧
    ∃ a u, BlankOn Q e o L B' a u ∧ ro_less Q e o a q
  have step : ∀ (A' B' : X → Prop), (∀ a, PairedOutputs Q e o K L A' a ↔ B' a) →
      ∀ b, BlankOn Q e o L A' q b → R' B' := by
    intro A' B' same b old
    exact thermal_blank_advance w ee kc lp two
      (fun y d ay yd => (same d).mp (.inl ⟨y,y,ay,ay,yd⟩)) old
  refine run R' (fun B' same => step _ B' same z hit) ?_
  rintro A' B' ⟨⟨x,_,hx,_⟩,_⟩ same
  exact step _ _ same x hx

#print axioms thermal_pass_radii
#print axioms thermal_pass_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
