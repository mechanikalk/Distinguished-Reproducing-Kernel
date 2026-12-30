import OPLengthRest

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

/-- Every positive multiplicity occurs at a second prime if
    the endpoint returns modulo r and its sum divides r^k. -/
theorem op_length_pair (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hr : CountPrime Q e o r) (rd : ¬ CountDvd Q e o r d)
    (pow : rpow_at Q e o r k a) (read : DivisorRead Q e o x c s) (sa : CountDvd Q e o s a)
    (xe : CongruentCount Q e o r x e) (hq : CountPrime Q e o q) (qx : CountDvd Q e o q x)
    (tj : CountMultiplicity Q e o q x j) (je : IntrinsicSum Q j e h) :
    CountPrime Q e o h ∧ ∃ z, CountPrime Q e o z ∧ CountDvd Q e o z x ∧
      CountMultiplicity Q e o z x j ∧ ¬ SameRow Q q z := by
  obtain ⟨i,y,m,f',b,l,u,ti,full,ym,free,power,base,_,bu⟩ := op_split_read w hq read
  obtain ⟨hm,_,hu⟩ := count_read_counts w base.2
  obtain ⟨hy,_,hb⟩ := count_read_counts w power.2
  have ba := cd_trans w (show CountDvd Q e o b s from ⟨u,hu,bu⟩) sa
  have ij := tally_unique w (hit_weight w q) ti tj
  obtain ⟨hh,_,miss⟩ := op_pure_order w two hr rd pow hq
    (rpow_move w full am_refl ij am_refl) power ((multiplicity_support w hq tj).mp qx) ba je
  have ua := cd_trans w (show CountDvd Q e o u s from ⟨b,hb,aq_comm w bu (cd_axis w hu)⟩) sa
  obtain ⟨z,hz,zm,tz⟩ := (op_length_rest w two hr rd pow base ua je hh).resolve_right
    (fun period => miss (op_length_complement w hr hy ym xe period))
  have diff : ¬ SameRow Q q z := fun eq => free (cd_move w zm (am_rev eq) am_refl)
  have missing := (multiplicity_power w hq full z).2 diff
  have zero := ((an_group w).reversible.toProbeSum.zero (ra_origin w) j).1
  exact ⟨hh,z,hz,cd_trans w zm ⟨y,hy,aq_comm w ym (cd_axis w hm)⟩,
    tally_product w missing tz ym zero,diff⟩

#print axioms op_length_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
