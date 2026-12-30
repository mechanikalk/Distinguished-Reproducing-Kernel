import OPCoverShort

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

/-- A single comparison excludes every prime already present in
    the short scan or in the additional positive count. -/
theorem op_cover_fresh (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (dg : Smaller Q e o d g)
    (hh : rc_count Q e o h) (nh : ¬ SameRow Q h o) (hm : rc_count Q e o m)
    (da : am_mul Q e o d g a) (gg : am_mul Q e o g g z) (zz : am_mul Q e o z z t)
    (gq : am_mul Q e o g z q) (th : am_mul Q e o t h m)
    (dy : am_mul Q e o d h y) (yy : am_mul Q e o y y k)
    (ke : IntrinsicSum Q k e n) (gv : rpow_at Q e o g g v) (nv : Within Q e o n v)
    (am : am_mul Q e o a m x) (xx : am_mul Q e o x x c)
    (ce : IntrinsicSum Q c e j) (jv : Within Q e o j v)
    (short : OPBatch Q e o d o h s) (long : OPBatch Q e o a o m u)
    (he : rc_count Q e o i) (ne : ¬ SameRow Q i o)
    (vh : rpow_at Q e o v h b) (ev : Within Q e o i b) :
    ∃ p, CountPrime Q e o p ∧ CountDvd Q e o p u ∧ (¬ CountDvd Q e o p s) ∧
      ¬ CountDvd Q e o p i := by
  have hd := rc_succ (count_one w) two
  have hg := rpow_count gv
  have ha := count_mul w hd hg da
  obtain ⟨_,hs,ns⟩ := op_batch_live w hd (rc_null am_refl) short
  obtain ⟨a',hc,se⟩ := cd_mul w hs he
  obtain ⟨l,_,sz,_⟩ := rpow_total w (cd_axis w hc) (count_mul w hg hg gg)
  obtain ⟨r,_,gm,_⟩ := rpow_total w (cd_axis w hg) hm
  have lr := op_cover_short w two hh nh dg gg zz gq th dy yy ke
    gv nv short he vh ev se sz gm
  obtain ⟨i',mm⟩ := (an_group w).reversible.toProbeSum.total m m
  obtain ⟨b',fac⟩ := op_fact_exists w (count_add w hm hm mm)
  obtain ⟨y',_,bl⟩ := cd_mul w (op_row_counts w fac).2 (op_period_power_count w hc sz)
  obtain ⟨p,hp,pu,miss⟩ := op_scan_miss w ha hm long mm fac gg gv am xx ce jv hc sz bl
    (op_scan_excess w two hg da hm long mm fac gm (op_pow_live w (aq_live w se ns ne) sz) lr bl)
  exact ⟨p,hp,pu,fun ps => miss (cd_trans w ps ⟨i,he,se⟩),
    fun pi => miss (cd_trans w pi ⟨s,hs,aq_comm w se (cd_axis w he)⟩)⟩

#print axioms op_cover_fresh
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
