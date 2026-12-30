import ThermalMateTest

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

/-- On a live output row the contact test can itself be an
    output row. In scalar notation the test is the adjoint of the
    inverse. The cube comes from the actual input label. -/
theorem thermal_mate_contact (w : rw_marked Q e o f M D P)
    (ee : Q e e) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hx : TableLabels K L x) (live : ¬ Origin Q x) :
    ∃ t, TableLabels K L t ∧ Q x t := by
  obtain ⟨c,cx⟩ := repeat_label w kc lp hx
  obtain ⟨b,_,_,_,xb,_⟩ := am_inverse w (cube_input w cx).2
    (fun xo => live ((am_is_zero w).mpr xo))
  obtain ⟨a,ab⟩ := repeat_inverse w cx (.inr xb)
  obtain ⟨p,t,_,kt,bt⟩ := repeat_emit w kc ab
  exact ⟨t,⟨e,p,.inl kt⟩,(thermal_contact_one w ee).mpr (hs_pair_product w bt xb)⟩

/-- The test is total on the emitted labels, including the blank.
    No decision procedure for the input collection is needed. -/
theorem thermal_mate_total (w : rw_marked Q e o f M D P)
    (ee : Q e e) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hx : TableLabels K L x) : ∃ t, TableLabels K L t ∧ LabelMate K L e x t := by
  rcases ag_classify w x with ox|⟨a,xa⟩
  · exact ⟨x,hx,(thermal_mate_read w ee kc lp).mpr (.inr ⟨ox,ox⟩)⟩
  obtain ⟨t,ht,xt⟩ := thermal_mate_contact w ee kc lp hx (fun ox => ox a xa)
  exact ⟨t,ht,(thermal_mate_read w ee kc lp).mpr (.inl xt)⟩

/-- Even if the test point is arbitrary, two emitted rows
    passing the same test agree at every point. -/
theorem thermal_mate_single (w : rw_marked Q e o f M D P)
    (ee : Q e e) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hx : TableLabels K L x) (hy : TableLabels K L y)
    (xt : LabelMate K L e x t) (yt : LabelMate K L e y t) : SameRow Q x y := by
  rcases (thermal_mate_read w ee kc lp).mp xt with a|⟨ox,ot⟩
  · rcases (thermal_mate_read w ee kc lp).mp yt with b|⟨_,ot⟩
    · obtain ⟨_,cx⟩ := repeat_label w kc lp hx
      obtain ⟨_,cy⟩ := repeat_label w kc lp hy
      exact (ac_level w (cube_input w cx).2 (cube_input w cy).2 b).mpr a
    exact (ot x (w.1 x t a)).elim
  rcases (thermal_mate_read w ee kc lp).mp yt with b|⟨oy,_⟩
  · exact (ot y (w.1 y t b)).elim
  exact am_trans ((am_is_zero w).mp ox) (am_rev ((am_is_zero w).mp oy))

/-- Two applications recover a row up to every allowed change
    of name. The intermediate test is always another output. -/
theorem thermal_mate_twice (w : rw_marked Q e o f M D P)
    (ee : Q e e) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hx : TableLabels K L x) (hy : TableLabels K L y) :
    SameRow Q x y ↔ ∃ t, TableLabels K L t ∧ LabelMate K L e x t ∧ LabelMate K L e t y := by
  constructor
  · intro xy
    obtain ⟨t,ht,xt⟩ := thermal_mate_total w ee kc lp hx
    exact ⟨t,ht,xt,thermal_mate_symm w ee kc lp (thermal_mate_move w ee kc lp xy xt)⟩
  rintro ⟨_,_,xt,ty⟩
  exact thermal_mate_single w ee kc lp hx hy xt (thermal_mate_symm w ee kc lp ty)

#print axioms thermal_mate_contact
#print axioms thermal_mate_total
#print axioms thermal_mate_single
#print axioms thermal_mate_twice
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
