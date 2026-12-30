import ThermalSpreadRead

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

/-- Read each energy with its own first spread. The two doubled
    temperatures come from the opposite members of the pair.
    There is no subtraction, conserved value or count test here. -/
def WeightedEnergy (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (r s k i T S E : X) : Prop :=
  ∃ m p D C V G u v, SpreadReport Q e o K L r s k i m p T S D C V G ∧
    IntrinsicSum Q S S u ∧ IntrinsicSum Q T T v ∧ SpreadMix Q e o u v D C E

theorem thermal_excess_reading (w : rw_marked Q e o f M D₀ P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s) (five : IntrinsicSum Q r s k)
    (four : am_mul Q e o r r c)
    (ci : rc_count Q e o i) (ni : ¬ SameRow Q i o) :
    ∃ T S E, WeightedEnergy Q e o K L r s k i T S E := by
  obtain ⟨m,p,T,S,D,C,V,G,report⟩ := thermal_spread_report w ee kc lp two three five ci ni
  obtain ⟨u,v,E,_,tt,ss,_,_,_,_,_,_,_,mix,_⟩ :=
    thermal_spread_read w ee kc lp two three five four report
  exact ⟨T,S,E,m,p,D,C,V,G,u,v,report,ss,tt,mix⟩

/-- Weight representatives and the energy name can all change.
    Every reading still uses the balance of its actual second forms. -/
theorem thermal_excess_balance (w : rw_marked Q e o f M D₀ P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s) (five : IntrinsicSum Q r s k)
    (four : am_mul Q e o r r c)
    (report : SpreadReport Q e o K L r s k i m p T S D C V G)
    (ss : IntrinsicSum Q S S u) (tt : IntrinsicSum Q T T v)
    (mix : SpreadMix Q e o u v D C E) :
    ∃ h, am_mul Q e o r E h ∧ IntrinsicSum Q h G c := by
  obtain ⟨u',v',E',h,tt',ss',_,_,uv,_,_,test,_,_,re,hg,only⟩ :=
    thermal_spread_read w ee kc lp two three five four report
  obtain ⟨a,b,ud,vc,ab⟩ := mix
  have mix' : SpreadMix Q e o u' v' D C E := ⟨a,b,
    am_move w ud ((an_group w).single ss ss') am_refl am_refl,
    am_move w vc ((an_group w).single tt tt') am_refl am_refl,ab⟩
  have eq := ((only _ _ uv).2 test E).mp mix'
  exact ⟨h,am_move w re am_refl (am_rev eq) am_refl,hg⟩

#print axioms WeightedEnergy
#print axioms thermal_excess_reading
#print axioms thermal_excess_balance
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
