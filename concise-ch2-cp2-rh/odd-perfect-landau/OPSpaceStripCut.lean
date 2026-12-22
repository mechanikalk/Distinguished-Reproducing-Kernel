import OPSpacePair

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

variable {S : X → Prop} {A : X → X → Prop} {J : X}

/-- Removing the divisor shared by p and r preserves any divisor
    on a third mark that was present before the removal. -/
theorem op_space_strip_cut (w : rw_marked Q e o f M D P)
    (big : ∀ p c, S p → A p c → rc_count Q e o c ∧ Smaller Q e o J c)
    (thin : ∀ p r s c d, S p → S r → S s → (¬ SameRow Q p r) →
      (¬ SameRow Q p s) → (¬ SameRow Q r s) → A p c → A r c → A s d →
      CountCoprime Q e o c d)
    (sp : S p) (sr : S r) (rp : ¬ SameRow Q r p) (pc : A p c) (rc : A r c)
    (nu : ¬ SameRow Q u o) (hv : rc_count Q e o v) (cv : am_mul Q e o c v u) :
    ∀ s d, S s → (¬ SameRow Q s p) → (¬ SameRow Q s r) → A s d →
      CountDvd Q e o d u → CountDvd Q e o d v := by
  intro s d ss diff other sd du
  have hc := (big p c sp pc).1
  have hd := (big s d ss sd).1
  have nc : ¬ SameRow Q c o := fun co => nu ((am_zero w cv).mpr (.inl co))
  have cop := thin p r s c d sp sr ss (fun pr => rp (am_rev pr))
    (fun ps => diff (am_rev ps)) (fun rs => other (am_rev rs)) pc rc sd
  obtain ⟨a,_,cd⟩ := cd_mul w hc hd
  exact op_unscale w nc hd cd cv (crt_product_dvd w hc hd cd cop ⟨v,hv,cv⟩ du)

#print axioms op_space_strip_cut
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
