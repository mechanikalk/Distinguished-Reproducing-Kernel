import ThermalBlankRatios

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

/-- The spread measured at any peak of a positive stage is the
    quadrance with exactly one blank. This also identifies the two
    sides of that threshold on every measured shell. -/
theorem thermal_peak_window (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (ee : Q e e)
    (two : IntrinsicSum Q e e r) {V' : X → Prop}
    (nz : ¬ SameRow Q n o) (run : RetentionAfter Q e o K L (SameRow Q o) n V')
    (top : RadiusPeak Q e o V' y m) (hy : hs_pair Q e o true e y e y h)
    (ht : am_mul Q e o h t e) :
    ro_less Q e o t e ∧ (∀ q, SingleBlank Q e o L V' q ↔ SameRow Q q t) ∧
    ∀ H q b, RadialCell Q e o H q b →
      ((¬ ∃ z, BlankOn Q e o L V' q z) ↔ ro_less Q e o q t) ∧
      (SplitBlank Q e o L V' q ↔ ro_less Q e o t q) := by
  obtain ⟨d,i,_,p,x,u,ci,ni,peak,ip,_,cell,_,one,all⟩ :=
    thermal_blank_stage w ee k' l' two nz run
  obtain ⟨b,nb,ib⟩ := top.2.2 d i peak.1 peak.2.1
  have mi := peak.2.2 y m top.1 top.2.1
  have im := (rc_add_zero w (thermal_gap_vanishes w ib nb mi am_refl)).mp ib
  have eh := (ag_rows w am_refl im am_refl).mpr ((shell_equations (m:=o) w top.2.1).1.mp hy)
  obtain ⟨_,_,_,ep,xu,_⟩ := thermal_cell_read w cell
  obtain ⟨v,ix,_⟩ := am_total w (ad_axis w ip) x
  have iv := ag_distrib w ep (am_one_right w (ad_axis w ip)) ip ix
  have hu := am_compose w (am_move w ix am_refl am_refl
    ((an_group w).single iv (an_swap w eh))) xu ip
  have ut := (am_cancel w (compact_positive w hy).2 hu ht).mpr am_refl
  have te := (ro_dilate w (inverse_positive w (compact_positive w hy) ht)
    (am_one_right w (ad_axis w (am_reverse w ht))) (am_reverse w ht)).mp
      ⟨i,⟨roc_nonnegative w ci,ni⟩,eh⟩
  refine ⟨te,fun q => (one q).trans ⟨fun qu => am_trans qu ut,
    fun qt => am_trans qt (am_rev ut)⟩,?_⟩
  intro H q b qb
  obtain ⟨none,many⟩ := all H q b qb
  exact ⟨none.trans ⟨fun qu => ro_lt_rows w qu am_refl ut,
    fun qt => ro_lt_rows w qt am_refl (am_rev ut)⟩,
    many.trans ⟨fun uq => ro_lt_rows w uq ut am_refl,
      fun tq => ro_lt_rows w tq (am_rev ut) am_refl⟩⟩

#print axioms thermal_peak_window
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
