import OPOrbitUnequal

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f f' a b c d g h i j k l m n p q r s t u v x y z : X}


/-- For a power Y=q^j dividing the half reading, an exact sum r
    forces j ≤ k. At any other power r^x divide L=k+1 by x.
    The signed comparison at the remainder forces j ≤ 2u,
    where u is the quotient from that same division. -/
theorem op_orbit_length {A P' Y L : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hr : CountPrime Q e o r) (hq : CountPrime Q e o q)
    (hg : rc_count Q e o g) (eg : Smaller Q e o e g) (dg : IntrinsicSum Q d g r)
    (pow : rpow_at Q e o r k A) (first : DivisorRead Q e o A i P')
    (pe : IntrinsicSum Q P' e n) (zz : IntrinsicSum Q z z n)
    (full : rpow_at Q e o q j Y) (scan : DivisorRead Q e o Y l b)
    (rx : rpow_at Q e o r x b) (nj : ¬ SameRow Q j o)
    (yz : CountDvd Q e o Y z) (ke : IntrinsicSum Q k e L) :
    SameRow Q x e ∧ Within Q e o j k ∨ (¬ SameRow Q x e) ∧
      ∃ u v U', rc_count Q e o u ∧ am_mul Q e o u x v ∧ IntrinsicSum Q u u U' ∧
        Within Q e o j U' ∧ Within Q e o v L := by
  rcases hs_row_cases w x e with xe|ne
  · have br := rpow_congr w rx (rpow_one w (cd_axis w hr.1)) am_refl xe
    exact .inl ⟨xe,op_orbit_unit_length w two hr hq pow first pe zz full scan br yz⟩
  obtain ⟨hY,_,hb⟩ := count_read_counts w scan.2
  have rb := op_donor_power_hit w hr rx hq full scan nj (cd_self w hb)
  have nx := (multiplicity_support w hr ((multiplicity_power w hr rx r).1 am_refl)).mp rb
  have hx := rpow_count rx
  obtain ⟨a,ha,ae⟩ := (rc_cases hx).resolve_left nx
  have na : ¬ SameRow Q a o := fun ao => ne (am_rev ((rc_add_zero w ao).mp (an_swap w ae)))
  have dx : Within Q e o d x := op_many_succ w ⟨a,ha,na,an_swap w ae⟩ two
  obtain ⟨u,c,hu,hc,cx,v,xu,vc⟩ := residue_exists w (rc_succ (rpow_count pow) ke) hx nx
  have ux := aq_comm w xu (cd_axis w hu)
  obtain ⟨h,hh,he⟩ := (rc_cases hq.1).resolve_left hq.2.1
  obtain ⟨C,_,pc,_⟩ := rpow_total w (cd_axis w hr.1) hc
  obtain ⟨H,_,ph,_⟩ := rpow_total w (cd_axis w hh) hu
  have hH := op_period_power_count w hh ph
  obtain ⟨T,hT,gh⟩ := cd_mul w hg hH
  obtain ⟨s,ct⟩ := (an_group w).reversible.toProbeSum.total C T
  have sign := op_orbit_sign w two hr hg dg pow first pe zz hq full scan rx yz ke
    hh he ux vc pc ph gh
  have diff := op_orbit_unequal w two hr hg eg dg pc hH gh
  have ys := op_cap_signed w hY (op_period_power_count w hr.1 pc) hT ct diff sign
  obtain ⟨U',uu⟩ := (an_group w).reversible.toProbeSum.total u u
  have ju := op_orbit_ratio w two hr hq hg eg dg full scan rx cx pc dx hh he ph uu gh ct ys
  exact .inr ⟨ne,u,v,U',hu,ux,uu,ju,c,hc,vc⟩

#print axioms op_orbit_length
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
