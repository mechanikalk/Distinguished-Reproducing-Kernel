import OPTriShortMiss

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

/-- If the other factors return freely, the only mixed square
    would have to give the impossible correction. -/
theorem op_tri_sole (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hr : CountPrime Q e o r) (rt : ¬ SameRow Q r t) (rr : am_mul Q e o r r p)
    (hg : rc_count Q e o g) (rg : CountDvd Q e o r g) (eg : IntrinsicSum Q e g x)
    (hs : rc_count Q e o s) (se : CongruentCount Q e o r s e)
    (rs : am_mul Q e o r s a) (gg : IntrinsicSum Q g g a)
    (xe : CongruentCount Q e o r x e) (nx : ¬ CongruentCount Q e o p x e)
    (hq : CountPrime Q e o q) (one : CongruentCount Q e o t q e)
    (full : rpow_at Q e o q d y) (scan : DivisorRead Q e o y i c)
    (rh : rpow_at Q e o r h b) (tb : am_mul Q e o t b c) (rv : CountDvd Q e o r c)
    (hm : rc_count Q e o m) (ym : am_mul Q e o y m x)
    (back : OPFreePeriod Q e o r p m) : False := by
  have ht := count_prime_three w two three
  obtain ⟨tr,h',v',u',z',hh,he,vv,du,uu,eq⟩ :=
    op_hept_constraint w ht ht three hr rt rt rr hg rg eg hs se rs gg xe nx
      hq full scan rh tb rv hm ym back
  have lu := am_compose w (op_four w two three four) du ((ri_double w two).mpr uu)
  exact op_tri_short_miss w two three four hr rt hq one full scan tr hh he vv lu eq

/-- A mixed reading which does not contain r² must be exactly 3r. -/
theorem op_tri_thin (w : rw_marked Q e o f M D P)
    (ht : CountPrime Q e o t) (hr : CountPrime Q e o r)
    (rt : ¬ SameRow Q r t) (rr : am_mul Q e o r r p)
    (rh : rpow_at Q e o r h b) (tb : am_mul Q e o t b c)
    (rc : CountDvd Q e o r c) (miss : ¬ CountDvd Q e o p c) : am_mul Q e o t r c := by
  have hb := op_period_power_count w hr.1 rh
  have ne : ¬ SameRow Q b e := fun be => op_distinct_free w ht hr (fun tr => rt (am_rev tr))
    (cd_move w rc am_refl (am_congr w tb (am_one_right w (cd_axis w ht.1)) am_refl be))
  have br := (op_pure_twice w hr rh rr hb (cd_self w hb) ne).resolve_right
    (fun pb => miss (cd_trans w pb ⟨t,ht.1,aq_comm w tb (cd_axis w hb)⟩))
  exact am_move w tb am_refl br am_refl

#print axioms op_tri_sole
#print axioms op_tri_thin
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
