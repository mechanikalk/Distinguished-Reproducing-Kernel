import ThermalLargeSupply
import ThermalRetentionGrowth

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

/-- Take all rows in collections whose members can be reproduced.
    Monotonicity gives exact return for this union. The preceding
    supply shows it contains every scale in the sense of radii. -/
theorem thermal_pass_greatest (w : rw_marked Q e o f M D P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    let F := PairedOutputs Q e o K L
    let G' := fun z => ∃ B' : X → Prop, B' z ∧ ∀ a, B' a → F B' a
    (∀ z, F G' z ↔ G' z) ∧ (∀ r, ro_real_square Q e o r → InsideRadii Q e o G' r) ∧
    ∀ B' : X → Prop, (∀ a, B' a → F B' a) → ∀ z, B' z → G' z := by
  intro F G'
  have emit : ∀ z, G' z → F G' z := by
    rintro z ⟨B',bz,keep⟩
    exact thermal_pair_map Q e o K L (U':=B') (V':=G')
      (fun y by' => ⟨B',by',keep⟩) z (keep z bz)
  refine ⟨fun z => ⟨fun hz => ⟨F G',hz,thermal_pair_map Q e o K L emit⟩,emit z⟩,
    ?_,fun B' keep _ bz => ⟨B',bz,keep⟩⟩
  obtain ⟨B',rich,keep⟩ := thermal_large_supply w ee kc lp
  intro r nr
  obtain ⟨x,s,bx,xx,rs⟩ := rich r nr
  exact ⟨x,s,⟨B',bx,keep⟩,xx,rs⟩

/-- Uniqueness of the nonempty return is equivalent to the
    recovered counts exceeding every positive scalar. -/
theorem thermal_pass_unique (w : rw_marked Q e o f M D P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) :
    (∀ B' : X → Prop, (∃ x, B' x) → PairPass Q e o K L B' B' →
      ∀ z, B' z ↔ ReachedRows Q e o K L z) ↔
    ∀ g, ro_positive Q e o g → ∃ n, rc_count Q e o n ∧ ro_less Q e o g n := by
  let H' := ReachedRows Q e o K L
  obtain ⟨he,fixed,least⟩ := thermal_pair_least w ee kc lp
  have first := thermal_pass_step fixed
  refine Iff.trans ?_ (thermal_retention_cofinal w kc lp)
  constructor
  · intro unique g pg
    obtain ⟨big,rich,_⟩ := thermal_pass_greatest w ee kc lp
    obtain ⟨x,s,bx,xx,gs⟩ := rich g pg.1
    obtain ⟨i,V',run,hit⟩ := (unique _ ⟨x,bx⟩ (thermal_pass_step big) x).mp bx
    exact ⟨i,V',x,s,run,hit,xx,gs⟩
  intro co B' live loop
  have back := least B' live (fun z => ((thermal_pass_period w ee kc lp two B').mp loop z).mp)
  have sub : ∀ z, B' z → H' z := by
    refine (thermal_pass_order w ee kc lp two loop first).mpr ?_
    intro x m bx xx
    rcases ro_cases w m with mo|nz
    · exact ⟨e,e,he,ap_scalar w am_unit,ro_lt_rows w
        ((ro_pos_iff w).mp (ro_unit w)) (am_rev mo) am_refl⟩
    obtain ⟨i,V',y,s,run,hit,yy,ms⟩ := co m ⟨ro_diag w xx,nz⟩
    exact ⟨y,s,⟨i,V',run,hit⟩,yy,ms⟩
  exact fun z => ⟨sub z,back z⟩

#print axioms thermal_pass_greatest
#print axioms thermal_pass_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
