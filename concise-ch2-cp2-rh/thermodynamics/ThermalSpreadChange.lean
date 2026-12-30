import ThermalSpreadRead
import ThermalSpreadOrder
import ThermalSpreadTransfer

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

/-- Every pair of weights passing the two unit tests gives the same
    energy at its stage. Two different stages then fix the coefficient
    and the constant when the second product has its measured unit. -/
theorem thermal_spread_change (w : rw_marked Q e o f M D₀ P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s) (five : IntrinsicSum Q r s k)
    (four : am_mul Q e o r r c) (nine : am_mul Q e o s s d)
    {T' S' D' C' V' G' : X}
    (one : SpreadReport Q e o K L r s k i m p T S D C V G)
    (next : SpreadReport Q e o K L r s k j n q T' S' D' C' V' G')
    (ij : ro_less Q e o i j) :
    ro_less Q e o G G' ∧ ro_less Q e o V V' ∧
    ∃ u v u' v' E I h l, IntrinsicSum Q u v e ∧ SpreadMix Q e o u v m p e ∧
      SpreadMix Q e o u v D C E ∧ IntrinsicSum Q u' v' e ∧ SpreadMix Q e o u' v' n q e ∧
      SpreadMix Q e o u' v' D' C' I ∧
      (∀ a b, IntrinsicSum Q a b e → SpreadMix Q e o a b m p e →
        ∀ Y, SpreadMix Q e o a b D C Y ↔ SameRow Q Y E) ∧
      (∀ a b, IntrinsicSum Q a b e → SpreadMix Q e o a b n q e →
        ∀ Y, SpreadMix Q e o a b D' C' Y ↔ SameRow Q Y I) ∧
      am_mul Q e o r E h ∧ IntrinsicSum Q h G c ∧ am_mul Q e o r I l ∧
      IntrinsicSum Q l G' c ∧ ro_less Q e o I E ∧
      (∃ a b, ro_positive Q e o a ∧ IntrinsicSum Q I a E ∧
        IntrinsicSum Q a a b ∧ IntrinsicSum Q G b G') ∧
      ∀ t z, (∃ x y, am_mul Q e o t E x ∧ IntrinsicSum Q x G z ∧
        am_mul Q e o t I y ∧ IntrinsicSum Q y G' z) ↔ SameRow Q t r ∧ SameRow Q z c := by
  obtain ⟨gg,vv⟩ := thermal_spread_order w ee kc lp two three five four nine one next ij
  obtain ⟨u,v,E,h,_,_,_,_,uv,_,_,mix,_,read,re,hg,all⟩ :=
    thermal_spread_read w ee kc lp two three five four one
  obtain ⟨u',v',I,l,_,_,_,_,uv',_,_,mix',_,read',ri,lg,all'⟩ :=
    thermal_spread_read w ee kc lp two three five four next
  obtain ⟨⟨a,b,pa,ia,aa,gb⟩,only⟩ := thermal_spread_transfer w two re hg ri lg gg
  exact ⟨gg,vv,u,v,u',v',E,I,h,l,uv,mix,read,uv',mix',read',
    fun _ _ ab => (all _ _ ab).2,fun _ _ ab => (all' _ _ ab).2,
    re,hg,ri,lg,⟨a,pa,ia⟩,⟨a,b,pa,ia,aa,gb⟩,only⟩

#print axioms thermal_spread_change
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
