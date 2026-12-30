import OPOrbitThin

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


/-- A single threshold depending only on m works for every pure
    reading of a positive prime power dividing the half reading.
    Split at length 4m. The short side uses the bound independent of
    the base, and the long side uses both exact readings. -/
theorem op_orbit_uniform (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) :
    ∃ D' F B, IntrinsicSum Q m m D' ∧ IntrinsicSum Q D' D' F ∧
      rc_count Q e o B ∧ Within Q e o F B ∧
      ∀ r g k A i p n z q j Y l b x y, CountPrime Q e o r → rc_count Q e o g →
        Smaller Q e o e g → IntrinsicSum Q d g r → Smaller Q e o B k →
        rpow_at Q e o r k A → DivisorRead Q e o A i p → IntrinsicSum Q p e n →
        IntrinsicSum Q z z n → CountPrime Q e o q → rpow_at Q e o q j Y →
        (¬ SameRow Q j o) → CountDvd Q e o Y z → DivisorRead Q e o Y l b →
        rpow_at Q e o r x b → am_mul Q e o m x y → Within Q e o y k := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨D',mm⟩ := plus m m
  obtain ⟨F,dd⟩ := plus D' D'
  have hd := count_add w hm hm mm
  have hF := count_add w hd hd dd
  have nd : ¬ SameRow Q D' o := fun uo => nm (ro_proper w (roc_nonnegative w hm) (roc_nonnegative w hm)
    ((ag_rows w am_refl am_refl uo).mp mm)).1
  have nF : ¬ SameRow Q F o := fun fo => nd (ro_proper w (roc_nonnegative w hd)
    (roc_nonnegative w hd) ((ag_rows w am_refl am_refl fo).mp dd)).1
  obtain ⟨K,ff⟩ := plus F F
  have hK := count_add w hF hF ff
  obtain ⟨T,kk⟩ := plus K K
  obtain ⟨V,te⟩ := plus T e
  obtain ⟨W,hW,vk⟩ := cd_mul w (rc_succ (count_add w hK hK kk) te) hK
  obtain ⟨U,hU,mw⟩ := cd_mul w hm hW
  obtain ⟨B,fu⟩ := plus F U
  refine ⟨D',F,B,mm,dd,count_add w hF hU fu,⟨U,hU,fu⟩,?_⟩
  intro r g k A i p n z q j Y l b x y hr hg eg dg high pow first pe zz hq full nj yz scan rx mx
  obtain ⟨L,ke⟩ := plus k e
  obtain ⟨h,je⟩ := plus j e
  have hk := rpow_count pow
  have hj := rpow_count full
  rcases op_bound w (rc_succ hj je) hF with hf|fh
  · have qy := (multiplicity_support w hq ((multiplicity_power w hq full q).1 am_refl)).mpr nj
    obtain ⟨a,ha,_,xa⟩ := op_orbit_mark w two hr hg eg dg pow first pe zz hq (cd_trans w qy yz)
      full scan rx je nj hf hF nF ff kk te vk
    obtain ⟨v,hv,_,bv⟩ := high
    exact within_trans w (op_within_mul w hm ⟨a,ha,xa⟩ mx mw)
      (within_trans w ⟨F,hF,an_swap w fu⟩ ⟨v,hv,bv⟩)
  have nk : ¬ SameRow Q k o := fun ko => read_no_back w high
    ⟨B,count_add w hF hU fu,an_swap w ((rc_add_zero w ko).mpr am_refl)⟩
  exact op_orbit_thin w two hk nk ke (rpow_count rx) hj je hm mm dd fh mx
    (op_orbit_length w two hr hq hg eg dg pow first pe zz full scan rx nj yz ke)

#print axioms op_orbit_uniform
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
