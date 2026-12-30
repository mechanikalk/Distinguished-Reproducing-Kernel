import OPHeptCycle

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

/-- In the unit branch with the full power dividing the
    multiplier, the second scan excludes seven copies as well. -/
theorem op_hept_min {F S N : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q t d F)
    (six : IntrinsicSum Q t t i) (seven : IntrinsicSum Q t l S)
    (hr : CountPrime Q e o r) (rd : ¬ CountDvd Q e o r d)
    (pow : rpow_at Q e o r k a) (power : DivisorRead Q e o a h b)
    (hp : CountPrime Q e o p) (bp : SameRow Q b p)
    (second : DivisorRead Q e o x j u) (uv : SameRow Q u v)
    (pe : IntrinsicSum Q p e q) (hy : rc_count Q e o y) (dy : am_mul Q e o d y q)
    (hv : rc_count Q e o v) (yv : am_mul Q e o y v m) (ax : am_mul Q e o a x m)
    (odd : ¬ CountDvd Q e o d m) (free : ¬ CountDvd Q e o r x)
    (av : CountDvd Q e o a v) (tt : am_mul Q e o t t N) (na : am_mul Q e o N a c) :
    Within Q e o c v := by
  have law := an_group w
  have one := count_one w
  have hd := rc_succ one two
  have ht := rc_succ hd three
  have hs := count_add w ht (rc_succ ht four) seven
  have ha := (count_read_counts w power.2).1
  obtain ⟨g,_,fa⟩ := cd_mul w (count_add w ht hd five) ha
  obtain ⟨n,_,da⟩ := cd_mul w hd ha
  obtain ⟨s,_,sa⟩ := cd_mul w hs ha
  have fd := bezout_translate w (az_rotate w three two four) five seven
  have low := op_quint_min w two three four five hr rd pow power hp bp second uv pe hy dy hv yv ax
    odd free av fa ((ri_double w two).mp da) (ad_right w law fd fa da sa)
  rcases hs_row_cases w s v with same|diff
  · have sv := am_move w sa am_refl am_refl same
    obtain ⟨n',_,sy⟩ := cd_mul w hs hy
    have an := op_reassociate w (aq_comm w sv (cd_axis w ha)) sy (aq_comm w yv (cd_axis w hv))
    have sx := am_move w sy am_refl am_refl ((am_cancel w power.1 an ax).mpr am_refl)
    have ox : ¬ CountDvd Q e o d x := fun dx =>
      odd (cd_trans w dx ⟨a,ha,aq_comm w ax (cd_axis w (count_read_counts w second.2).1)⟩)
    exact (op_hept_cycle w two three four five six seven hr rd pow power hp bp hy
      ((ri_double w two).mp dy) pe sx second (am_move w sv am_refl am_refl (am_rev uv)) ox
      (fun rs => free ⟨y,hy,am_move w sx (am_rev rs) am_refl am_refl⟩)).elim
  have ov : ¬ CountDvd Q e o d v := fun dv =>
    odd (cd_trans w dv ⟨y,hy,aq_comm w yv (cd_axis w hv)⟩)
  exact op_seven_next w two three four six seven ha av ov sa tt na low diff

#print axioms op_hept_min
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
