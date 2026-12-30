import CountCRT
import CountProgression

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

def CountRemainderLaws (Q : X → X → Prop) (e o : X) : Prop :=
  (∀ a d, rc_count Q e o a → rc_count Q e o d →
    (∀ g, CountGCD Q e o a d g → CountBezout Q e o a d g) ∧
    (CountCoprime Q e o a d ↔ CountBezout Q e o a d e) ∧
    ((¬ SameRow Q d o) →
      (CountCoprime Q e o a d ↔ ∃ x, CountInverse Q e o d a x) ∧
      ∀ x y, CountInverse Q e o d a x → CountInverse Q e o d a y → CongruentCount Q e o d x y)) ∧
  (∀ m n p, rc_count Q e o m → rc_count Q e o n →
    (¬ SameRow Q m o) → (¬ SameRow Q n o) → am_mul Q e o m n p →
    (CountCoprime Q e o m n ↔ ∃ z, CongruentCount Q e o m z o ∧ CongruentCount Q e o n z e) ∧
    (CountCoprime Q e o m n ↔ ∀ x y,
      CongruentCount Q e o m x y → CongruentCount Q e o n x y → CongruentCount Q e o p x y) ∧
    (CountCoprime Q e o m n → ∀ a b, rc_count Q e o a → rc_count Q e o b →
      ∃ r, rc_count Q e o r ∧ Smaller Q e o r p ∧
        CongruentCount Q e o m r a ∧ CongruentCount Q e o n r b ∧
        ∀ y, (CongruentCount Q e o m y a ∧ CongruentCount Q e o n y b ↔
          CongruentCount Q e o p y r) ∧
          (Smaller Q e o y p → CongruentCount Q e o m y a →
            CongruentCount Q e o n y b → SameRow Q y r))) ∧
  ∃ m n p, IntrinsicSum Q e e m ∧ IntrinsicSum Q m e n ∧ am_mul Q e o m n p ∧
    CountCoprime Q e o m n ∧ (¬ CountCoprime Q e o m m) ∧
    ∃ r, rc_count Q e o r ∧ Smaller Q e o r p ∧
      CongruentCount Q e o m r o ∧ CongruentCount Q e o n r e

theorem count_remainder_laws (w : rw_marked Q e o f M D P) : CountRemainderLaws Q e o := by
  refine ⟨fun _ _ ha hd => ⟨fun _ => count_bezout w ha hd,count_coprime_bezout w ha hd,
    fun nd => ⟨count_inverse_iff w ha hd nd,fun _ _ => count_inverse_unique w hd nd⟩⟩,
    fun _ _ _ hm hn nm nn mn => ⟨crt_zero_one_iff w hm hn nm nn,crt_unique_iff w hm hn nm nn mn,
      fun cop _ _ => count_crt w hm hn nm nn mn cop⟩,?_⟩
  obtain ⟨m,_,_,two,_,_,hm,_⟩ := root_examples w
  obtain ⟨n,three⟩ := (an_group w).reversible.toProbeSum.total m e
  have hn := count_prime_three w two three
  obtain ⟨p,_,mn⟩ := cd_mul w hm.1 hn.1
  have cop := (count_coprime_bezout w hm.1 hn.1).mpr
    ⟨e,e,m,n,count_one w,count_one w,am_one_right w (cd_axis w hm.1),
      am_one_right w (cd_axis w hn.1),.inl three⟩
  have self := cd_self w hm.1
  obtain ⟨r,hr,rp,ro,re,_⟩ := count_crt w hm.1 hn.1 hm.2.1 hn.2.1 mn cop
    (rc_null am_refl) (count_one w)
  exact ⟨m,n,p,two,three,mn,cop,fun bad => hm.2.2.1 (bad m hm.1 self self),r,hr,rp,ro,re⟩

#print axioms CountRemainderLaws
#print axioms count_remainder_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
