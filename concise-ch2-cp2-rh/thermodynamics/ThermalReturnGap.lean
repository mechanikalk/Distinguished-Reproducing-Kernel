import ThermalMultiplier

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

/-- The measured return (3F + 4)G = 9F and the balance 2E + G = 4
    determine a positive excess x over one half. Clearing the same
    factor 3F + 4 in both identities gives (3F + 4)x = 6. -/
theorem thermal_return_gap (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (four : am_mul Q e o r r c) (six : am_mul Q e o s r g)
    (nine : am_mul Q e o s s d) (half : am_mul Q e o r B e)
    (wt : am_mul Q e o r E h) (hg : IntrinsicSum Q h G c)
    (pf : ro_positive Q e o F) (sf : am_mul Q e o s F z)
    (zc : IntrinsicSum Q z c l) (lg : am_mul Q e o l G j) (df : am_mul Q e o d F j) :
    ∃ x, IntrinsicSum Q B x E ∧ ro_positive Q e o x ∧ am_mul Q e o l x g := by
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  have ps := ro_rise w pr.1 (ro_unit w) three
  have pl := ro_rise w (ro_times w ps pf sf).1 (ro_times w pr pr four) zc
  obtain ⟨x,px,lx,_⟩ := thermal_divide w pl (ro_times w ps pr six)
  have rr := ad_axis w four
  have rl := ad_axis w lg
  obtain ⟨y,rx,_⟩ := am_total w rr x
  obtain ⟨_,rg,_⟩ := am_total w rr g
  have ly := raq_cross w rx lx rg
  -- Both l(G + 2x) and 3l are the same sum 9F + 12.
  have sc := thermal_reassociate w six four (aq_comm w rg (am_closed w six rr))
  have sz := thermal_reassociate w nine sf df
  obtain ⟨_,ls,_⟩ := am_total w rl s
  have add := ag_distrib w zc sz sc (aq_comm w ls (ad_axis w sf))
  obtain ⟨v,gy⟩ := (an_group w).reversible.toProbeSum.total G y
  obtain ⟨_,lv,_⟩ := am_total w rl v
  have vs := (am_cancel w pl.2 lv ls).mpr ((an_group w).single (ag_distrib w gy lg ly lv) add)
  have gs := (ag_rows w am_refl am_refl vs).mp gy
  -- Cancel G from 2E + G = 4 and (1 + 2x) + G = 4.
  have se := thermal_regroup w three two ((ri_double w two).mp four)
  have ey := az_difference w se (an_swap w hg) gs
  obtain ⟨a,bx⟩ := (an_group w).reversible.toProbeSum.total B x
  obtain ⟨_,ra,_⟩ := am_total w rr a
  have ae := (am_cancel w pr.2 ra wt).mpr ((an_group w).single (ag_distrib w bx half rx ra) ey)
  exact ⟨x,(ag_rows w am_refl am_refl ae).mp bx,px,lx⟩

#print axioms thermal_return_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
