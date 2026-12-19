import HRField
import HRPairing

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f z z' s q q' c c' x x' m : X}
variable {α : Type} {I : α → Prop} {ι : α}
variable {F : (α → X → Prop) → X → Prop}
variable {A : X → X → (α → X) → (α → X) → Prop}
variable {J : ((X → X → X) × α × α) → Prop}
variable {H : (((X → X → X) × α × α) → X → Prop) → X → Prop}
variable {Φ Ρ Ψ Ω : ((X → X → X) × α × α) → X}

/-- Both boundary readings use the same response term and input pairing. -/
def HRBalance (Q : X → X → Prop) (e o z z' m l r : X) : Prop :=
  ∃ g a b, am_mul Q e o z m a ∧ am_mul Q e o z' m b ∧
    IntrinsicSum Q g a l ∧ IntrinsicSum Q g b r

/-- Test each fixed trial against the other. Reversing the second
    comparison gives both readings with the same orientation. -/
theorem hr_mixed (w : rw_marked Q e o f M D P) (idx : IndexSum Q o J H)
    (head : HKHead Q ι A) (split : HKSplit Q ι ι F F H)
    (rz' : Aligned Q e z') (star : am_star Q e o s z')
    (fixed : HRFixed Q e o I F ι A z q c x Φ Ρ)
    (fixed' : HRFixed Q e o I F ι A s q' c' x' Ψ Ω)
    (pm : HRPair Q e o H Φ Ψ m) :
    ∃ l r, ap_value Q e o c x' l ∧ ap_value Q e o x c' r ∧ HRBalance Q e o z z' m l r := by
  obtain ⟨y,j,one,last⟩ := fixed
  obtain ⟨y',j',two,last'⟩ := fixed'
  have left := hr_field w head split one
  have right := hr_field w head split two
  obtain ⟨l,test,cl⟩ := hr_closed w left right.1 last'.1
  obtain ⟨t,test',ct⟩ := hr_closed w right left.1 last.1
  obtain ⟨g,n,a,pg,pn,za,ga⟩ := hr_strip w idx test
  obtain ⟨g',m',b',pg',pm',sb,gb'⟩ := hr_strip w idx test'
  obtain ⟨b,r,zb,gb,tr⟩ := hr_reverse w idx rz' star pg pg' pm pm' sb gb'
  exact ⟨l,r,ap_compat w cl am_refl (hr_mid head two) am_refl,
    ap_swap w (ap_compat w ct am_refl (hr_mid head one) am_refl) tr,
    g,a,b,am_move w za am_refl (hr_pair_same w idx pn pm) am_refl,zb,ga,gb⟩

/-- At a blank midpoint source the two boundary readings vanish.
    The positive input pairing then allows cancellation of the mass. -/
theorem hr_real (w : rw_marked Q e o f M D P) (idx : IndexSum Q o J H)
    (head : HKHead Q ι A) (split : HKSplit Q ι ι F F H)
    (rz : Aligned Q e z) (fixed : HRFixed Q e o I F ι A z q o x Φ Ρ)
    (pos : ro_positive Q e o m) (pm : HRPair Q e o H Φ Φ m) : am_star Q e o z z := by
  obtain ⟨z',rz',star,_⟩ := am_star_total w rz
  obtain ⟨l,r,ol,xr,g,a,b,za,zb,ga,gb⟩ := hr_mixed w idx head split rz' star fixed fixed pm
  have lr := am_trans (ap_unique w ol (ap_zero w x)) (am_rev (ap_unique w xr (weak_zero w x)))
  have ab := (an_group w).cancel ga gb lr
  have rm := am_star_axis w (ro_self w pos.1)
  exact am_star_move w star am_refl
    ((am_cancel w pos.2 (aq_comm w zb rm) (aq_comm w za rm)).mpr (am_rev ab))

#print axioms HRBalance
#print axioms hr_mixed
#print axioms hr_real
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
