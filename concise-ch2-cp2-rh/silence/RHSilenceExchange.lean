import RHSilenceGroup

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Two left inverses of the same argument agree. -/
theorem silence_cancel (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (assoc : ∀ a b c u v, CrossReading Q e f d a b c → CrossReading Q e f d e a u →
      CrossReading Q e f d e c v → CrossReading Q e f d u b v)
    (perp : ∀ x, (Contact.A Q e x ↔ ∀ t, Contact.A Q f t → ¬ Q x t) ∧
      (Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t))
    (ay : CrossReading Q e f d a y o) (by' : CrossReading Q e f d b y o)
    (yc : CrossReading Q e f d y c o) : Contact.Row Q a b := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have oa := silence_assoc r ee fe probe both de df assoc yc ay (silence_zero zero perp ay.1)
  have ob := silence_assoc r ee fe probe both de df assoc yc by' (silence_zero zero perp by'.1)
  exact diag_unique r both de df oa ob

/-- Commutation of the unnormalized diagonal sum. The proof
    works on rows, before either of the two motions is defined. -/
theorem silence_exchange (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (perp : ∀ x, (Contact.A Q e x ↔ ∀ t, Contact.A Q f t → ¬ Q x t) ∧
      (Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t))
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (assoc : ∀ a b c u v, CrossReading Q e f d a b c → CrossReading Q e f d e a u →
      CrossReading Q e f d e c v → CrossReading Q e f d u b v)
    (fill : ∀ a b, Contact.A Q e a → Contact.A Q e b → ∃ c, CrossReading Q e f d a b c)
    (comm : hs_pair_order Q)
    (opposite : CrossReading Q e f d e n o)
    (ab : CrossReading Q e f d a b c) (ba : CrossReading Q e f d b a v) : Contact.Row Q c v := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have fe := (perp e).1.mp (.inl am_refl)
  obtain ⟨_,_,pair,neg⟩ := silence_negative r zero ee fe both de df comm opposite
  obtain ⟨x,ax⟩ := pair.1.1 a
  obtain ⟨y,by'⟩ := pair.1.1 b
  obtain ⟨z,cz⟩ := pair.1.1 c
  obtain ⟨w,zw⟩ := pair.1.1 z
  have xy := corner_pair sym pair ax by' cz ab
  obtain ⟨u,au⟩ := fill a z ab.1 xy.2.2.1
  have oy := silence_assoc r ee fe probe both de df assoc xy (neg a x ab.1 ax) au
  have uy := diag_unique r both de df oy (silence_blank sym norm zero fe probe de df xy.2.1)
  have ay := corner_name au am_refl am_refl uy
  have vz := silence_assoc r ee fe probe both de df assoc ay ba (neg b y ab.2.1 by')
  exact silence_cancel r zero ee fe probe both de df assoc perp
    (neg c z ab.2.2.1 cz) vz (neg z w xy.2.2.1 zw)

#print axioms silence_cancel
#print axioms silence_exchange
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
