import OPNineGap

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

/-- Both comparisons use eight copies of the same reading.
    For a base above three compare 2·5 to 9+1.
    At three compare 4·3 to 11+1. -/
theorem op_nine_scale {F S N U : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q t d F)
    (six : IntrinsicSum Q t t i) (seven : IntrinsicSum Q t l S)
    (tt : am_mul Q e o t t N) (eleven : IntrinsicSum Q N d U) :
    ∃ x y z, IntrinsicSum Q S e x ∧ am_mul Q e o d l x ∧
      IntrinsicSum Q N e y ∧ am_mul Q e o d F y ∧
      IntrinsicSum Q U e z ∧ am_mul Q e o l t z := by
  have ht := rc_succ (rc_succ (count_one w) two) three
  have plus := (an_group w).reversible.toProbeSum.total
  have fd := bezout_translate w (az_rotate w three two four) five seven
  have it := ad_right w (an_group w) three ((ri_double w two).mpr six) am_one_left tt
  have sd := bezout_translate w (an_swap w three) (bezout_translate w four six seven) it
  obtain ⟨x,ll⟩ := plus l l
  obtain ⟨y,ny⟩ := plus N e
  obtain ⟨z,_,lz⟩ := cd_mul w (rc_succ ht four) ht
  have st := az_rotate w sd three ny
  have ff := az_rotate w fd (an_swap w five) st
  have nt := ad_right w (an_group w) four tt am_one_left lz
  exact ⟨x,y,z,bezout_translate w four (an_swap w seven) ll,(ri_double w two).mpr ll,
    ny,(ri_double w two).mpr ff,bezout_translate w three eleven nt,lz⟩

#print axioms op_nine_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
