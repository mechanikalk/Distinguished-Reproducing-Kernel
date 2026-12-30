import HBView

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
variable {α : Type} {I : α → Prop} {F : (α → X → Prop) → X → Prop}
variable {R : (α → X) → (α → X) → Prop} {φ ρ : α → X}
variable {N U V W B C D₁ E Y Z T L A₀ A₁ X₀ X₁ : (X × (α → X)) × (X × (α → X))}
variable {A A' B' : X × (α → X)}
variable {D₀ E₀ : X → X → Prop}
variable {S : X → Prop} {G : (X → X → Prop) → X → Prop}

variable {T₁ T₂ T₃ : X → X → X → Prop}
variable {J₀ : X → X → Prop}

/-- A proposed relation must reach an aligned target for every aligned
    input. Test every pair of proposed matches against the two original
    tables. Neither a function nor a linear rule is assumed. -/
def HBFit (Q : X → X → Prop) (e : X) (T₁ T₂ : X → X → X → Prop)
    (J₀ : X → X → Prop) : Prop :=
  (∀ x, Aligned Q e x → ∃ u, Aligned Q e u ∧ J₀ x u) ∧
  ∀ x y u v m n, J₀ x u → J₀ y v → T₁ x y m → T₂ u v n → SameRow Q m n

/-- Compare each trial with the image of the unit. -/
theorem hb_unit_test (w : rw_marked Q e o f M D P)
    (one : HBView Q e o h r T₁) (two : HBView Q e o h s T₂)
    (fit : HBFit Q e T₁ T₂ J₀) (unit : J₀ e c) (cd : am_star Q e o c d)
    (rx : Aligned Q e x) (ru : Aligned Q e u) (trial : J₀ x u) :
    ∃ m k, Aligned Q e m ∧ am_mul Q e o r m x ∧ am_mul Q e o u d k ∧ am_mul Q e o s m k := by
  obtain ⟨m,first⟩ := hb_total w one rx am_unit
  obtain ⟨n,second⟩ := hb_total w two ru (am_star_axis w cd)
  have mn := fit.2 _ _ _ _ _ _ trial unit first second
  obtain ⟨rm,_,xe,ma⟩ := hb_value w one first am_star_one
  obtain ⟨_,k,ud,nk⟩ := hb_value w two second cd
  exact ⟨m,k,rm,am_move w ma am_refl am_refl
    (am_congr w xe (am_one_right w rx) am_refl am_refl),ud,
    am_move w nk am_refl (am_rev mn) am_refl⟩

/-- Every passing relation acts by a single multiplier on measured
    rows. Its squared magnitude times the first mass is the second. -/
theorem hb_force (w : rw_marked Q e o f M D P)
    (one : HBView Q e o h r T₁) (two : HBView Q e o h s T₂)
    (fit : HBFit Q e T₁ T₂ J₀) (rc : Aligned Q e c) (unit : J₀ e c) :
    (∃ k, NormAt Q e o c k ∧ am_mul Q e o k r s) ∧
    ∀ x u, Aligned Q e x → Aligned Q e u → J₀ x u → am_mul Q e o c x u := by
  obtain ⟨d,rd,cd,_⟩ := am_star_total w rc
  obtain ⟨_,k,rm₀,rm,cc,sm⟩ := hb_unit_test w one two fit unit cd am_unit rc unit
  have sr := am_star_axis w (ro_self w (hb_positive w two).1)
  have kr := am_compose w sm (aq_comm w rm rm₀) (am_one_right w sr)
  have nd : ¬ SameRow Q d o := fun zero =>
    (hb_positive w two).2 ((am_zero w kr).mpr (.inl ((am_zero w cc).mpr (.inr zero))))
  refine ⟨⟨k,⟨d,cd,cc⟩,kr⟩,?_⟩
  intro x u rx ru trial
  obtain ⟨m,l,_,mx,ud,ml⟩ := hb_unit_test w one two fit unit cd rx ru trial
  obtain ⟨v,cx,_⟩ := am_total w rc x
  obtain ⟨t,vd,_⟩ := am_total w (am_closed w cx rx) d
  have kt := am_compose w (aq_comm w cc rd) cx (aq_comm w vd rd)
  have tl := am_assoc w kr mx ml kt
  exact am_move w cx am_refl am_refl (ho_cancel w nd (am_move w vd am_refl am_refl (am_rev tl)) ud)

/-- The same magnitude condition suffices for all pairs, with no
    restriction on phase. -/
theorem hb_preserve (w : rw_marked Q e o f M D P)
    (one : HBView Q e o h r T₁) (two : HBView Q e o h s T₂)
    (mag : NormAt Q e o c k) (kr : am_mul Q e o k r s) :
    HBFit Q e T₁ T₂ (am_mul Q e o c) := by
  obtain ⟨d,cd,cc⟩ := mag
  have rc := am_star_axis w cd
  constructor
  · intro x rx
    obtain ⟨u,cu,_⟩ := am_total w rc x
    exact ⟨u,am_closed w cu rx,cu⟩
  intro x y u v m n xu yv first second
  have axes : Aligned Q e y ∧ Aligned Q e v := by
    obtain ⟨_,_,_,_,_,_,_,_,idx,_,_,_,_,rfl⟩ := one
    obtain ⟨_,_,_,right,_⟩ := first
    have ry := ht_pair_axis w idx right.2.2
    exact ⟨ry,am_closed w yv ry⟩
  obtain ⟨z,_,yz,_⟩ := am_star_total w axes.1
  obtain ⟨l,_,vl,_⟩ := am_star_total w axes.2
  obtain ⟨_,t,xz,rm⟩ := hb_value w one first yz
  obtain ⟨_,j,ul,sn⟩ := hb_value w two second vl
  obtain ⟨p,kp,_⟩ := am_total w (ad_axis w kr) t
  have up := aq_quad w cc xz xu (hy_reverse_mul w cd yz vl yv) kp
  exact (am_cancel w (hb_positive w two).2 (am_compose w kr rm kp) sn).mpr
    (am_congr w up ul am_refl am_refl)

theorem hb_exact (w : rw_marked Q e o f M D P)
    (one : HBView Q e o h r T₁) (two : HBView Q e o h s T₂)
    (rc : Aligned Q e c) :
    HBFit Q e T₁ T₂ (am_mul Q e o c) ↔ ∃ k, NormAt Q e o c k ∧ am_mul Q e o k r s := by
  exact ⟨fun fit => (hb_force w one two fit rc (am_one_right w rc)).1,
    fun ⟨_,mag,kr⟩ => hb_preserve w one two mag kr⟩

#print axioms HBFit
#print axioms hb_unit_test
#print axioms hb_force
#print axioms hb_preserve
#print axioms hb_exact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
