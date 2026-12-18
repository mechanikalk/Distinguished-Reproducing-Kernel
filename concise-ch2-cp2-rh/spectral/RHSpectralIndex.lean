import RHSpectralDirections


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
variable {A B C U V W : X × X} {R S T Z : X × X × X}
variable {ι : Type} {I : ι → Prop} {H : (ι → X → Prop) → X → Prop}
variable {Y : ι → X × X} {N : ι → ι → X} {u₁ u₂ u₃ u₄ : ι → X}

variable {κ : Type} {J : κ → Prop} {G : (κ → X → Prop) → X → Prop}
variable {F : κ → ι → X} {vals : κ → X} {α β γ δ : κ}

/-- Bounds for arbitrary mutually orthogonal directions of the pullback form.
    The labels need not have distinct eigenvalues or even be eigenvectors. -/
theorem spectral_one (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (ry : ∀ i, I i → Aligned Q e (Y i).1)
    (ru : ∀ j, J j → ∀ i, I i → Aligned Q e (F j i))
    (orth : ∀ i j, J i → J j → i ≠ j → GramMixed Q e o false H Y (F i) (F j) o)
    (val : ∀ i, J i → ∃ t, GramMixed Q e o false H Y (F i) (F i) t ∧
      ∃ p, ro_positive Q e o p ∧ IntrinsicSum Q t p o)
    {α β : κ} (ha : J α) (hb : J β)
    (nab : α ≠ β) : False := by
  obtain ⟨A,ra,la⟩ := spectral_lift w sum ry (ru _ ha) false
  obtain ⟨_,ma,pa,sa,za⟩ := val _ ha
  have aa := spectral_mixed w sum ry ra la (ru _ ha) la ma
  obtain ⟨B,rb,lb⟩ := spectral_lift w sum ry (ru _ hb) false
  obtain ⟨_,mb,pb,sb,zb⟩ := val _ hb
  have bb := spectral_mixed w sum ry rb lb (ru _ hb) lb mb
  have ab := spectral_miss w sum ry ra la (ru _ hb) lb (orth _ _ ha hb nab)
  exact spectral_negative w aa bb za zb sa sb ab

theorem spectral_two (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (ry : ∀ i, I i → Aligned Q e (Y i).1)
    (ru : ∀ j, J j → ∀ i, I i → Aligned Q e (F j i))
    (orth : ∀ i j, J i → J j → i ≠ j → GramMixed Q e o false H Y (F i) (F j) o)
    (val : ∀ i, J i → ∃ t, GramMixed Q e o false H Y (F i) (F i) t ∧
      ro_positive Q e o t)
    {α β γ : κ} (ha : J α) (hb : J β) (hc : J γ)
    (nab : α ≠ β) (nac : α ≠ γ) (nbc : β ≠ γ) : False := by
  obtain ⟨A,ra,la⟩ := spectral_lift w sum ry (ru _ ha) false
  obtain ⟨_,ma,pa⟩ := val _ ha
  have aa := spectral_mixed w sum ry ra la (ru _ ha) la ma
  obtain ⟨B,rb,lb⟩ := spectral_lift w sum ry (ru _ hb) false
  obtain ⟨_,mb,pb⟩ := val _ hb
  have bb := spectral_mixed w sum ry rb lb (ru _ hb) lb mb
  obtain ⟨C,rc,lc⟩ := spectral_lift w sum ry (ru _ hc) false
  obtain ⟨_,mc,pc⟩ := val _ hc
  have cc := spectral_mixed w sum ry rc lc (ru _ hc) lc mc
  have ab := spectral_miss w sum ry ra la (ru _ hb) lb (orth _ _ ha hb nab)
  have ac := spectral_miss w sum ry ra la (ru _ hc) lc (orth _ _ ha hc nac)
  have bc := spectral_miss w sum ry rb lb (ru _ hc) lc (orth _ _ hb hc nbc)
  exact spectral_positive w aa bb cc pa pb pc ab ac bc

theorem spectral_three (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (ry : ∀ i, I i → Aligned Q e (Y i).1)
    (ru : ∀ j, J j → ∀ i, I i → Aligned Q e (F j i))
    (orth : ∀ i j, J i → J j → i ≠ j → GramMixed Q e o sign H Y (F i) (F j) o)
    (val : ∀ i, J i → ∃ t, GramMixed Q e o sign H Y (F i) (F i) t ∧
      ¬ SameRow Q t o)
    {α β γ δ : κ} (ha : J α) (hb : J β) (hc : J γ) (hd : J δ)
    (nab : α ≠ β) (nac : α ≠ γ) (nad : α ≠ δ) (nbc : β ≠ γ) (nbd : β ≠ δ) (ncd : γ ≠ δ) : False := by
  obtain ⟨A,ra,la⟩ := spectral_lift w sum ry (ru _ ha) sign
  obtain ⟨_,ma,pa⟩ := val _ ha
  have aa := spectral_mixed w sum ry ra la (ru _ ha) la ma
  obtain ⟨B,rb,lb⟩ := spectral_lift w sum ry (ru _ hb) sign
  obtain ⟨_,mb,pb⟩ := val _ hb
  have bb := spectral_mixed w sum ry rb lb (ru _ hb) lb mb
  obtain ⟨C,rc,lc⟩ := spectral_lift w sum ry (ru _ hc) sign
  obtain ⟨_,mc,pc⟩ := val _ hc
  have cc := spectral_mixed w sum ry rc lc (ru _ hc) lc mc
  obtain ⟨D,rd,ld⟩ := spectral_lift w sum ry (ru _ hd) sign
  obtain ⟨_,md,pd⟩ := val _ hd
  have dd := spectral_mixed w sum ry rd ld (ru _ hd) ld md
  have ab := spectral_miss w sum ry ra la (ru _ hb) lb (orth _ _ ha hb nab)
  have ac := spectral_miss w sum ry ra la (ru _ hc) lc (orth _ _ ha hc nac)
  have ad := spectral_miss w sum ry ra la (ru _ hd) ld (orth _ _ ha hd nad)
  have bc := spectral_miss w sum ry rb lb (ru _ hc) lc (orth _ _ hb hc nbc)
  have bd := spectral_miss w sum ry rb lb (ru _ hd) ld (orth _ _ hb hd nbd)
  have cd := spectral_miss w sum ry rc lc (ru _ hd) ld (orth _ _ hc hd ncd)
  exact pd (spectral_four w aa bb cc dd pa pb pc ab ac bc ad bd cd)

#print axioms spectral_one
#print axioms spectral_two
#print axioms spectral_three
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
