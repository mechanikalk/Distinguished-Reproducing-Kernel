import OPPascalSize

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

/-- c supplies every one-row gap between two factorial scans
    with total length one less than m. Here z is the full scan. -/
def OPSplitCover (Q : X → X → Prop) (e o m z c : X) : Prop :=
  ∀ a b i x y t v, OPFact Q e o a x → OPFact Q e o b y →
    IntrinsicSum Q a e i → IntrinsicSum Q i b m →
    am_mul Q e o x y t → am_mul Q e o c t v → CountDvd Q e o z v

/-- A gap at i gives divisibility by i itself. -/
theorem op_split_cover (w : rw_marked Q e o f M D P)
    (whole : OPFact Q e o m z) (hc : rc_count Q e o c) (cover : OPSplitCover Q e o m z c)
    (hi : rc_count Q e o i) (ni : ¬ SameRow Q i o) (im : Within Q e o i m) :
    CountDvd Q e o i c := by
  obtain ⟨a,ha,ai⟩ := (rc_cases hi).resolve_left ni
  obtain ⟨b,hb,ib⟩ := im
  obtain ⟨x,left⟩ := op_fact_exists w ha
  obtain ⟨y,right⟩ := op_fact_exists w hb
  have hx := (op_row_counts w left).2
  have hy := (op_row_counts w right).2
  obtain ⟨t,ht,xy⟩ := cd_mul w hx hy
  obtain ⟨v,_,ct⟩ := cd_mul w hc ht
  obtain ⟨u,hu,ix⟩ := cd_mul w hi hx
  obtain ⟨s,_,uy⟩ := cd_mul w hu hy
  have sz := op_fact_dvd w (op_fact_step w left ai ix) right ib whole uy
  have nt := aq_live w xy (op_band_all w left).1 (op_band_all w right).1
  exact op_unscale w nt hi (aq_comm w (op_reassociate w ix xy uy) (cd_axis w ht)) (aq_comm w ct (cd_axis w ht))
    (cd_trans w sz (cover a b i x y t v left right ai ib xy ct))

theorem op_split_one (w : rw_marked Q e o f M D P) (whole : OPFact Q e o e z) :
    OPSplitCover Q e o e z e := by
  have oe := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  obtain ⟨u,start,eu⟩ := op_fact_strip w (rc_null am_refl) oe whole
  have ze := am_congr w eu am_one_left am_refl (op_fact_zero w start am_refl)
  intro a b i x y t v left right _ _ xy et
  have ht := count_mul w (op_row_counts w left).2 (op_row_counts w right).2 xy
  exact ⟨t,ht,am_move w et (am_rev ze) am_refl am_refl⟩

#print axioms OPSplitCover
#print axioms op_split_cover
#print axioms op_split_one
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
