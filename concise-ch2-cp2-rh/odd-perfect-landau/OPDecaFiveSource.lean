import OPDecaBackImpossible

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

/-- The successor of five is twice three. An odd exponent therefore
    forces three into the reading at five. -/
theorem op_deca_five_source {F : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (full : rpow_at Q e o F j y) (oj : ¬ CountDvd Q e o d j)
    (first : DivisorRead Q e o y i b) :
    (¬ CountDvd Q e o d t) ∧ CountDvd Q e o t b := by
  have one := count_one w
  have hd := rc_succ one two
  have nd := roc_live w one two
  have ht := count_prime_three w two three
  have hf := op_five_prime w two three four five
  have ot : ¬ CountDvd Q e o d t := by
    intro dt
    obtain ⟨v,hv,dv⟩ := cd_diff w hd one (cd_self w hd) dt three
    exact am_one_live w (rc_injective w two
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 (factor_one w hd hv dv).1)
  obtain ⟨n,je⟩ := (an_group w).reversible.toProbeSum.total j e
  have ne := residue_add_right w hd nd (op_odd w two (rpow_count full) oj) one je two
  have dn := residue_dvd_transport w hd (residue_symm ne) (cd_self w hd)
  obtain ⟨u,fe⟩ := (an_group w).reversible.toProbeSum.total F e
  have tt := az_rotate w (az_rotate w four two five) three fe
  have tu := cd_add w (cd_self w ht.1) (cd_self w ht.1) tt
  exact ⟨ot,(op_minus_hit w two hf ht ot fe tu full first je).mpr dn⟩

#print axioms op_deca_five_source
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
