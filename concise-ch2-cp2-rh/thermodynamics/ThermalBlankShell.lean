import ThermalModeRadius
import ThermalBalance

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

/-- At the observed compact quadrance q, some retained input
    returns a blank on the full partner table against z. -/
def BlankOn (Q : X → X → Prop) (e o : X) (L : X → X → X → Prop)
    (V' : X → Prop) (q z : X) : Prop :=
  (∃ t, hs_read Q e o true e z e o q t) ∧ ∃ y, V' y ∧ L y z o

/-- Exactly one point up to agreement of rows. -/
def SingleBlank (Q : X → X → Prop) (e o : X) (L : X → X → X → Prop)
    (V' : X → Prop) (q : X) : Prop :=
  ∃ z, BlankOn Q e o L V' q z ∧ ∀ y, BlankOn Q e o L V' q y → SameRow Q y z

/-- At least two distinguishable points. -/
def SplitBlank (Q : X → X → Prop) (e o : X) (L : X → X → X → Prop)
    (V' : X → Prop) (q : X) : Prop :=
  ∃ y z, BlankOn Q e o L V' q y ∧ BlankOn Q e o L V' q z ∧ ¬ SameRow Q y z

theorem thermal_blank_disjoint {V' : X → Prop}
    (one : SingleBlank Q e o L V' q) (many : SplitBlank Q e o L V' q) : False := by
  obtain ⟨x,_,only⟩ := one
  obtain ⟨y,z,hy,hz,ne⟩ := many
  exact ne (am_trans (only y hy) (am_rev (only z hz)))

/-- Every proposed quadrance with a positive complementary spread
    occurs on a shell of the recovered plane. -/
theorem thermal_blank_shell (w : rw_marked Q e o f M D P)
    (nq : ro_real_square Q e o q) (pt : ro_positive Q e o t)
    (qt : IntrinsicSum Q q t e) : ∃ h a, RadialCell Q e o h q a := by
  obtain ⟨h,ph,th,_⟩ := thermal_divide w pt (ro_unit w)
  have ht := am_reverse w th
  obtain ⟨a,hq,_⟩ := am_total w (ad_axis w ht) q
  have ae := ag_distrib w qt hq ht (am_one_right w (ad_axis w ht))
  exact ⟨h,a,(thermal_cell_iff w).mpr ⟨an_swap w ae,ro_product w ph.1 nq hq,t,ht,qt⟩⟩

/-- A quadrance belongs to every point of the given squared radius. -/
theorem thermal_blank_read (w : rw_marked Q e o f M D P)
    (cell : RadialCell Q e o h q a) (zz : ap_value Q e o z z a) :
    ∃ t, hs_read Q e o true e z e o q t := by
  obtain ⟨ph,_,_,ea,hq,_⟩ := thermal_cell_read w cell
  obtain ⟨_,_,t,ht,qt⟩ := (thermal_cell_iff w).mp cell
  exact ⟨t,(zonal_coordinate (sign:=true) w zz am_refl ea).mpr ⟨ph.2,qt,ht,hq⟩⟩

/-- The blank is measured on the proposed radius, even when a
    different name or point supplied the quadrance. -/
theorem thermal_blank_point (w : rw_marked Q e o f M D P)
    (cell : RadialCell Q e o h q a) (read : ∃ t, hs_read Q e o true e z e o q t) :
    ap_value Q e o z z a := by
  obtain ⟨t,zt⟩ := read
  obtain ⟨b,zz,_⟩ := ap_total w z z
  obtain ⟨l,eb⟩ := (an_group w).reversible.toProbeSum.total e b
  have src : RadialCell Q e o l q b :=
    ⟨z,t,(shell_equations (m:=o) w zz).1.mpr eb,zz,zt⟩
  exact ap_compat w zz am_refl am_refl ((thermal_cell_order w src cell).2.mpr am_refl)

#print axioms BlankOn
#print axioms SingleBlank
#print axioms SplitBlank
#print axioms thermal_blank_disjoint
#print axioms thermal_blank_shell
#print axioms thermal_blank_read
#print axioms thermal_blank_point
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
