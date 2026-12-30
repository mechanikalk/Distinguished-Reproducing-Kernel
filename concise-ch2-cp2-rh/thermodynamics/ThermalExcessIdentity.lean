import ThermalPairChannels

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


/-- The excess above one half is six times the measured inverse
    9Z. Multiplication by 3F + 4 takes this excess back to six. -/
theorem thermal_excess_identity (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (four : am_mul Q e o r r c) (six : am_mul Q e o s r g)
    (nine : am_mul Q e o s s d) (gg : am_mul Q e o g g H)
    (half : am_mul Q e o r B e) (wt : am_mul Q e o r E h)
    (hg : IntrinsicSum Q h G c) (pz : ro_positive Q e o Z)
    (exch : ∃ t u, am_mul Q e o H Z t ∧ am_mul Q e o s t u ∧ IntrinsicSum Q G u s)
    (sf : am_mul Q e o s F z) (zc : IntrinsicSum Q z c l)
    (dz : am_mul Q e o d Z i) (li : am_mul Q e o l i e) :
    ∃ x y, IntrinsicSum Q B x E ∧ ro_positive Q e o x ∧ am_mul Q e o r x y ∧
      (∃ a, am_mul Q e o H Z a ∧ am_mul Q e o s a y) ∧ am_mul Q e o l x g := by
  obtain ⟨t,y,hz,st,gy⟩ := exch
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  have ps := ro_rise w pr.1 (ro_unit w) three
  have rr := ad_axis w half
  have cd := aq_quad w (aq_comm w six rr) (aq_comm w six rr) four nine gg
  have ci := thermal_reassociate w cd dz hz
  obtain ⟨b,ri,_⟩ := am_total w rr i
  obtain ⟨x,sb,_⟩ := am_total w (ad_axis w sf) b
  have gi := am_compose w six ri sb
  have rx := raq_cross w sb (thermal_reassociate w four ri ci) st
  have posI := ro_times w (ro_times w ps ps nine) pz dz
  have px := ro_times w ps (ro_times w pr posI ri) sb
  have sc := thermal_regroup w three two ((ri_double w two).mp four)
  have ey := az_difference w sc (an_swap w hg) gy
  obtain ⟨a,bx⟩ := (an_group w).reversible.toProbeSum.total B x
  obtain ⟨_,ra,_⟩ := am_total w rr a
  have ae := (am_cancel w pr.2 ra wt).mpr ((an_group w).single (ag_distrib w bx half rx ra) ey)
  refine ⟨x,y,(ag_rows w am_refl am_refl ae).mp bx,px,rx,⟨t,hz,st⟩,?_⟩
  -- Transport the two summands in (3F + 4)·i = 1 through the same six.
  have rl := ad_axis w li
  have rc := ad_axis w ci
  have rz := az_diff_axis w rc rl (an_swap w zc)
  obtain ⟨_,zi,_⟩ := am_total w rz i
  obtain ⟨_,zx,_⟩ := am_total w rz x
  obtain ⟨_,cx,_⟩ := am_total w rc x
  obtain ⟨_,lx,_⟩ := am_total w rl x
  have sum := ad_right w (an_group w) zc zi ci li
  have prod := ag_distrib w sum (raq_cross w zi gi zx) (raq_cross w ci gi cx)
    (am_one_right w (ad_axis w gi))
  exact am_move w lx am_refl am_refl ((an_group w).single
    (ad_right w (an_group w) zc zx cx lx) prod)

#print axioms thermal_excess_identity
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
