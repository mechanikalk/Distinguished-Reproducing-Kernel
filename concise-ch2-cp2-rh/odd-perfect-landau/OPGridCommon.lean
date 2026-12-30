import OPGridSplit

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

/-- Every visible prime of the same divisor V can use both readings
    on this one product W. No reading of one prime selects the product
    for another. -/
theorem op_grid_common {G : X → X → Prop} {L W V : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e h)
    (twelve : am_mul Q e o t l s) (sixteen : am_mul Q e o l l b)
    (scale : am_mul Q e o b k L) (fac : OPFact Q e o k a)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (run : OPGridRun Q e o (OPGridDist Q e o m) L G W)
    (hW : rc_count Q e o W) (nW : ¬ SameRow Q W o)
    (dg : am_mul Q e o d L g) (ds : am_mul Q e o d s j) (ji : am_mul Q e o j L i)
    (hV : rc_count Q e o V) (nV : ¬ SameRow Q V o) (Va : CountDvd Q e o V a)
    (visible : ∀ p, CountPrime Q e o p → CountDvd Q e o p V →
      TurnRoot Q e o p ∧ Within Q e o h p)
    (power : rpow_at Q e o V i x) : CountDvd Q e o x W := by
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have hs := count_mul w ht hl twelve
  have hk := (op_row_counts w fac).1
  have hL := count_mul w (count_mul w hl hl sixteen) hk scale
  refine op_grid_level_join (S := TurnRoot Q e o) (h := h) w two hs hL dg ds ji fac
    hV nV Va hW nW ?_ ?_ power
  · intro p hp pv
    obtain ⟨root,low⟩ := visible p hp pv
    exact ⟨root,low,(op_bound w hp.1 hk).resolve_right fun kp =>
      (op_band_all w fac).2.2 p hp kp (cd_trans w pv Va)⟩
  rintro p v u n y hp _ ⟨r,q,z,hr,rr,qe,root⟩ low pk tv sv gu py
  have odd : ¬ CountDvd Q e o p d := by
    intro pd
    have th : Within Q e o t h := within_trans w ⟨e,count_one w,four⟩ ⟨e,count_one w,five⟩
    exact read_no_back w ⟨e,count_one w,am_one_live w,three⟩
      (within_trans w th (within_trans w low (divisor_within w hp.1 (roc_live w (count_one w) two) pd)))
  have hu := count_mul w hs (tally_output w (hit_weight w p) tv) sv
  obtain ⟨c,uc⟩ := (an_group w).reversible.toProbeSum.total u e
  obtain ⟨b',_,pc⟩ := cd_mul w hp.1 (rc_succ hu uc)
  have fit := op_grid_level w two three four five twelve sixteen hk scale hp low pk fac tv sv uc pc
  exact op_grid_total w two hm nm hp odd hr rr qe root run hu uc pc fit dg gu py

#print axioms op_grid_common
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
