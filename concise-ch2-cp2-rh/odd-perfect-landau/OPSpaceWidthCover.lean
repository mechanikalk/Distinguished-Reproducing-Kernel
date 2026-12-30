import OPSpaceWidthBatch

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

/-- For J = L times the chosen depth, move the fixed exponent
    twenty times L² into the base before comparing the two products. -/
theorem op_space_width_cover {J N W T L A E B : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (eight : am_mul Q e o l d i) (nine : IntrinsicSum Q i e N) (ten : IntrinsicSum Q N e W)
    (twenty : am_mul Q e o d W T) (tl : am_mul Q e o T L A) (al : am_mul Q e o A L E)
    (de : rpow_at Q e o d E B) (bj : Smaller Q e o B J)
    (hk : rc_count Q e o k) (lk : am_mul Q e o L k J) (hJ : rc_count Q e o J)
    (nJ : ¬ SameRow Q J o) (hb : rc_count Q e o b) (jb : IntrinsicSum Q J b v)
    (ve : IntrinsicSum Q v e c) (low : Smaller Q e o b J) :
    ∃ g F U x y, rc_count Q e o g ∧ (¬ SameRow Q g o) ∧ am_mul Q e o d g F ∧
      (∀ a, rc_count Q e o a → (¬ SameRow Q a o) → Within Q e o a c → CountDvd Q e o a g) ∧
      OPBatch Q e o g o J U ∧ rpow_at Q e o J k x ∧ rpow_at Q e o x k y ∧ Smaller Q e o U y := by
  have hd := rc_succ (count_one w) two
  have hl := rc_succ (rc_succ hd three) four
  have hT := count_mul w hd (rc_succ (rc_succ (count_mul w hl hd eight) nine) ten) twenty
  have hv := count_add w hJ hb jb
  obtain ⟨z,_,dj⟩ := cd_mul w hd hJ
  obtain ⟨q,be⟩ := (an_group w).reversible.toProbeSum.total b e
  have cz := (op_shift w (az_rotate w jb be ve) ((ri_double w two).mp dj)).mpr
    (op_many_succ w low be)
  obtain ⟨m,hm,lc⟩ := cd_mul w hl (rc_succ hv ve)
  obtain ⟨s,_,dm,_⟩ := rpow_total w (cd_axis w hd) hm
  obtain ⟨g,hg,ng,gs,cover⟩ :=
    op_short_cover w two three four (rc_succ hv ve) (roc_live w hv ve) lc dm
  obtain ⟨F,_,dg⟩ := cd_mul w hd hg
  obtain ⟨U,batch⟩ := op_batch_exists w hg (rc_null am_refl) hJ
  obtain ⟨x,_,jx,_⟩ := rpow_total w (cd_axis w hJ) hk
  have hx := op_period_power_count w hJ jx
  obtain ⟨y,_,xy,_⟩ := rpow_total w (cd_axis w hx) hk
  refine ⟨g,F,U,x,y,hg,ng,dg,cover,batch,jx,xy,?_⟩
  obtain ⟨r,hr,kk⟩ := cd_mul w hk hk
  have hB := op_period_power_count w hd de
  obtain ⟨Z,_,br,_⟩ := rpow_total w (cd_axis w hB) hr
  obtain ⟨a,_,tj⟩ := cd_mul w hT hJ
  obtain ⟨V,_,er⟩ := cd_mul w (rpow_count de) hr
  have aj := aq_quad w al kk (am_compose w tl lk tj) lk er
  have uz := op_space_width_batch w two three four eight nine ten twenty hJ nJ dj cz
    lc dm hg gs batch tj aj (op_iterated_power w de br er)
  obtain ⟨p,hp,_,bp⟩ := bj
  have zy := op_pow_base w hB br (op_iterated_power w jx xy kk) ⟨p,hp,bp⟩
  have hu := (op_batch_live w hg (rc_null am_refl) batch).2.1
  exact (op_bound w (op_period_power_count w hx xy) hu).resolve_left fun yu =>
    read_no_back w uz (within_trans w zy yu)

#print axioms op_space_width_cover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
