import ThermalPredecessorTest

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

/-- The first complete evaluation has a single blank at one half.
    No input collection with a singleton shell can produce that value
    on its next full evaluation. -/
theorem thermal_single_first (w : rw_marked Q e o f M D P)
    (ee : Q e e) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) :
    let E' := RetainedRows Q e o K L (SameRow Q o)
    (∀ q, ¬ SingleBlank Q e o L (SameRow Q o) q) ∧
    ∃ a, RadialCell Q e o r a e ∧ IntrinsicSum Q a a e ∧ SingleBlank Q e o L E' a ∧
      ∀ V' q t, SingleBlank Q e o L V' q →
        SingleBlank Q e o L (RetainedRows Q e o K L V') t → ro_less Q e o t a := by
  intro E'
  refine ⟨?_,?_⟩
  · rintro q ⟨_,⟨_,y,oy,hit⟩,_⟩
    exact (am_is_zero w).mpr (am_rev oy) _ ((((thermal_contact_cell w ee kc lp).2 y _).1).mp hit)
  have initial : RadiusPeak Q e o (SameRow Q o) o o := by
    refine ⟨am_refl,ap_zero w o,?_⟩
    intro y t oy yy
    exact thermal_le_same w (ap_unique w yy (ap_compat w (ap_zero w o) oy oy am_refl))
  obtain ⟨d,m,_,_,od,_,_,_,_,_,_,_,top,_,only,_⟩ := thermal_retained_peak w kc lp initial
  have oe := (thermal_contact_cell w ee kc lp).1
  have de := (compact_entries w kc).2.1 o o d e od oe
  have me := ap_unique w (ap_compat w top.2.1 de de am_refl) (ap_scalar w am_unit)
  have pm := ro_pos_transfer w (ro_unit w) (am_rev me)
  have inv := am_move w (am_one_left (x:=e)) (am_rev me) am_refl am_refl
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  obtain ⟨a,_,ra,_⟩ := thermal_divide w pr (ro_unit w)
  have aa := (ri_double w two).mp ra
  have cell : RadialCell Q e o r a e := (thermal_cell_iff w).mpr ⟨two,(ro_unit w).1,a,ra,aa⟩
  have first := thermal_peak_single w ee kc lp cell top pm inv
    (fun y ey yy => (only y m ey yy).mp am_refl)
  refine ⟨a,cell,aa,first,?_⟩
  intro V' q t one next
  obtain ⟨pq,qe⟩ := (thermal_single_domain w ee kc lp two q).1.mp ⟨V',one⟩
  exact thermal_below_unit_cell w pq qe cell ((thermal_single_equation w ee kc lp two one t).mp next)

#print axioms thermal_single_first
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
