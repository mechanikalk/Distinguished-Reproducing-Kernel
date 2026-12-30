import ThermalObservationOrder
import ThermalCrossOrder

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

/-- Comparison of any two observations and all values of their
    crossed cells. The same strict order is read from raw contact,
    both tables, entropy, both ratios and both energy readings. -/
theorem thermal_order_comparison (w : rw_marked Q e o f M D P)
    (ee : Q e e) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (read : ∀ x y b, L x y b → (Q x y ↔ L e e b))
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s) (five : IntrinsicSum Q r s k)
    (four : am_mul Q e o r r c) (nine : am_mul Q e o s s d)
    {E' H' : X → Prop} {T' S' A' N' U' V' l' h' : X}
    (first : RetainedObservation Q e o K L r s k i E' x z m p T S A N U V l h)
    (other : RetainedObservation Q e o K L r s k j H' y v n q T' S' A' N' U' V' l' h') :
    (ro_less Q e o i j ↔ ¬ ∃ a, E' a ∧ Q a v) ∧
    (ro_less Q e o i j ↔ (∀ a, E' a → H' a) ∧ ∃ a, H' a ∧ ¬ E' a) ∧
    (ro_less Q e o i j ↔ ¬ ∃ a b, E' a ∧ L a v b ∧ L e e b) ∧
    EntropyBand Q e o A N l h ∧ EntropyBand Q e o A' N' l' h' ∧
    (ro_less Q e o i j ↔ ro_less Q e o h l') ∧
    (ro_less Q e o i j ↔ ro_less Q e o N N') ∧
    (ro_less Q e o i j ↔ ro_less Q e o T T') ∧
    (ro_less Q e o i j ↔ ro_less Q e o S' S) ∧
    (ro_less Q e o i j ↔ ro_less Q e o U U') ∧
    (ro_less Q e o i j ↔ ro_less Q e o V V') ∧
    (SameRow Q i j ↔ L x v o) ∧
    (∃ a b g t, K x v a ∧ K y z b ∧ L x v g ∧ L y z t) ∧
    ∀ a b g t, K x v a → K y z b → L x v g → L y z t →
      (SameRow Q i j ↔ L e e g) ∧
      (ro_less Q e o i j ↔ ro_less Q e o a b) ∧
      (ro_less Q e o i j ↔ ro_positive Q e o g) ∧
      ∃ u B J, am_mul Q e o x v u ∧ hs_cube Q e o u B ∧ ro_positive Q e o B ∧
        am_mul Q e o B b a ∧ am_mul Q e o B g J ∧ IntrinsicSum Q J t o := by
  obtain ⟨_,_,px,_,xz,_,_,_,_,left⟩ := thermal_observation_read w ee kc lp two three five first
  obtain ⟨_,_,py,_,yv,_,_,_,_,right⟩ := thermal_observation_read w ee kc lp two three five other
  obtain ⟨absent,inc⟩ := thermal_contact_precedence w ee kc lp
    first.1 other.1 first.2.1 other.2.1 first.2.2.1 other.2.2.1
  obtain ⟨same,less,gap,nn,tt,ss,uu,vv⟩ :=
    thermal_observation_order w ee kc lp two three five four nine first other
  obtain ⟨⟨a,ka,_⟩,g,lg,_⟩ := ac_total w x v
  obtain ⟨⟨b,kb,_⟩,t,lt,_⟩ := ac_total w y z
  have ax := (kc _ _ _).mpr ka
  have by' := (kc _ _ _).mpr kb
  have gx := (lp _ _ _).mpr lg
  have ty := (lp _ _ _).mpr lt
  have tie := (thermal_cross_order w ee kc lp px py xz yv ax by' gx ty).2.1
  have pole := (thermal_contact_cell w ee kc lp).2
  have label : ro_less Q e o i j ↔ ¬ ∃ a b, E' a ∧ L a v b ∧ L e e b := by
    constructor
    · rintro ij ⟨u,w',eu,lw,hit⟩
      exact absent.mp ij ⟨u,eu,(read _ _ _ lw).mpr hit⟩
    intro no
    apply absent.mpr
    rintro ⟨u,eu,uv⟩
    have lo := (pole u v).1.mpr uv
    exact no ⟨u,o,eu,lo,(read _ _ _ lo).mp uv⟩
  refine ⟨absent,inc,label,left,right,gap,nn,tt,ss,uu,vv,same.trans tie,⟨a,b,g,t,ax,by',gx,ty⟩,?_⟩
  intro a b g t ka kb lg lt
  obtain ⟨scale,_,cmp,sign⟩ := thermal_cross_order w ee kc lp px py xz yv ka kb lg lt
  exact ⟨((same.trans tie).trans (pole x v).1).trans (read _ _ _ lg),less.trans cmp,less.trans sign,scale⟩

#print axioms thermal_order_comparison
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
