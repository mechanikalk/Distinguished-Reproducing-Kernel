import ThermalObservationGrowth
import ThermalObservationTie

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

/-- The order tests reflect strict increase even when the
    collections were measured independently or at equal counts. -/
theorem thermal_observation_order (w : rw_marked Q e o f M D P)
    (ee : Q e e) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s) (five : IntrinsicSum Q r s k)
    (four : am_mul Q e o r r c) (nine : am_mul Q e o s s d)
    {E' H' : X → Prop} {T' S' A' N' U' V' l' h' : X}
    (first : RetainedObservation Q e o K L r s k i E' x z m p T S A N U V l h)
    (other : RetainedObservation Q e o K L r s k j H' y v n q T' S' A' N' U' V' l' h') :
    (SameRow Q i j ↔ SameRow Q x y) ∧
    (ro_less Q e o i j ↔ ro_less Q e o x y) ∧
    (ro_less Q e o i j ↔ ro_less Q e o h l') ∧
    (ro_less Q e o i j ↔ ro_less Q e o N N') ∧
    (ro_less Q e o i j ↔ ro_less Q e o T T') ∧
    (ro_less Q e o i j ↔ ro_less Q e o S' S) ∧
    (ro_less Q e o i j ↔ ro_less Q e o U U') ∧
    (ro_less Q e o i j ↔ ro_less Q e o V V') := by
  have grow := thermal_observation_growth w ee kc lp two three five four nine
    first other
  have rev := thermal_observation_growth w ee kc lp two three five four nine
    other first
  have left := (thermal_observation_read w ee kc lp two three five first).2.2.2.2.2.2.2.2.2
  have right := (thermal_observation_read w ee kc lp two three five other).2.2.2.2.2.2.2.2.2
  have lh := thermal_entropy_overlap w left left
  have lh' := thermal_entropy_overlap w right right
  have ci := thermal_retention_count first.1
  have cj := thermal_retention_count other.1
  have oppose {a b : X} (ba : ro_less Q e o b a) : ¬ ro_less Q e o a b :=
    fun ab => ro_strict w (ro_trans w ab ba) am_refl
  have impossible {P R : Prop} (hp : ¬ P) (hr : ¬ R) : P ↔ R :=
    ⟨fun a => (hp a).elim,fun b => (hr b).elim⟩
  have both {P R : Prop} (hp : P) (hr : R) : P ↔ R := ⟨fun _ => hr,fun _ => hp⟩
  rcases ro_total w (ro_self w (roc_nonnegative w ci)) (ro_self w (roc_nonnegative w cj)) with eq|ij|ji
  · obtain ⟨_,xy,hh,nn,tt,ss,uu,vv⟩ :=
      thermal_observation_tie w ee kc lp two three five four nine first other eq
    have no : ¬ ro_less Q e o i j := fun lt => ro_strict w lt eq
    have gap : ¬ ro_less Q e o h l' := fun lt =>
      ro_strict w (thermal_strict_weak w (ro_lt_rows w lt hh am_refl) lh') am_refl
    exact ⟨both eq xy,impossible no (fun lt => ro_strict w lt xy),impossible no gap,
      impossible no (fun lt => ro_strict w lt nn),impossible no (fun lt => ro_strict w lt tt),
      impossible no (fun lt => ro_strict w lt (am_rev ss)),impossible no (fun lt => ro_strict w lt uu),
      impossible no (fun lt => ro_strict w lt vv)⟩
  · obtain ⟨_,_,xy,gap,nn,tt,ss,uu,vv⟩ := grow ij
    exact ⟨impossible (ro_strict w ij) (ro_strict w xy),both ij xy,both ij gap,
      both ij nn,both ij tt,both ij ss,both ij uu,both ij vv⟩
  obtain ⟨_,_,yx,gap,nn,tt,ss,uu,vv⟩ := rev ji
  have no := oppose ji
  have lo := thermal_strict_weak w (thermal_le_lt w lh' gap) lh
  exact ⟨impossible (fun a => ro_strict w ji (am_rev a)) (fun a => ro_strict w yx (am_rev a)),
    impossible no (oppose yx),impossible no (oppose lo),impossible no (oppose nn),
    impossible no (oppose tt),impossible no (oppose ss),impossible no (oppose uu),
    impossible no (oppose vv)⟩

#print axioms thermal_observation_order
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
