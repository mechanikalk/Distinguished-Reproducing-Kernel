import OPInsideSmall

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

variable {G : X → X → Prop} {W : X}

/-- The same prime mark misses the grid on its own input side
    exactly when the cofactor is the unit. -/
theorem op_inside_own (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o) (dx : CountDvd Q e o d x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e n)
    (run : OPGridRun Q e o (OPGridDist Q e o x) a G W)
    (hW : rc_count Q e o W) (nW : ¬ SameRow Q W o)
    (hp : CountPrime Q e o p) (hq : rc_count Q e o q) (pq : am_mul Q e o p q n) :
    (¬ CountDvd Q e o p W) ↔ SameRow Q q e := by
  have hd := rc_succ (count_one w) two
  have ha := count_mul w hx hx xx
  constructor
  · intro diff
    obtain ⟨t,three⟩ := (an_group w).reversible.toProbeSum.total d e
    obtain ⟨l,four⟩ := (an_group w).reversible.toProbeSum.total t e
    obtain ⟨h,five⟩ := (an_group w).reversible.toProbeSum.total l e
    have ht := rc_succ hd three
    have hn := rc_succ ha ae
    obtain ⟨s,_,tn⟩ := cd_mul w ht hn
    obtain ⟨g,_,gl⟩ := cd_mul w (rc_succ (rc_succ ht four) five) ha
    obtain ⟨z,hz,da⟩ := cd_mul w hd ha
    obtain ⟨y,_,pow,_⟩ := rpow_total w (cd_axis w hn) hz
    have nz := aq_live w da (roc_live w (count_one w) two) (aq_live w xx nx nx)
    have sg := op_inside_end w two three four five hx nx dx xx ae tn gl
    refine (hs_row_cases w q e).resolve_right fun ne => diff (cd_trans w ⟨q,hq,pq⟩
      (cd_trans w (op_cell_base w hn nz pow) ?_))
    exact op_inside_full w two three four five hx nx xx run hW nW hx dx xx ae
      (fun prime => ne ((prime.2.2.2 p q hp.1 hq pq).resolve_left hp.2.2.1)) tn gl sg da pow
  intro qe
  have np := am_congr w pq (am_one_right w (cd_axis w hp.1)) am_refl qe
  exact op_inside_miss w hx xx hx ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩
    xx ((ag_rows w am_refl am_refl np).mp ae) hp run

#print axioms op_inside_own
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
