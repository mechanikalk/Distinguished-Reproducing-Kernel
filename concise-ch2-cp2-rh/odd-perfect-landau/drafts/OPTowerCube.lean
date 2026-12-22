import OPTowerRatio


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


/-- Multiply the bound x ≤ Cj² by x². The same x appears
    in jx ≤ v, yielding x³ ≤ C v². -/
theorem op_tower_cube {C : X} (w : rw_marked Q e o f M D P)
    (hj : rc_count Q e o j) (hx : rc_count Q e o x) (hv : rc_count Q e o v)
    (hC : rc_count Q e o C) (jj : am_mul Q e o j j a) (ca : am_mul Q e o C a b)
    (xb : Within Q e o x b) (jx : am_mul Q e o j x h) (hl : Within Q e o h v)
    (xx : am_mul Q e o x x c) (xc : am_mul Q e o x c n)
    (vv : am_mul Q e o v v y) (cy : am_mul Q e o C y z) : Within Q e o n z := by
  have hc := count_mul w hx hx xx
  have hh := count_mul w hj hx jx
  obtain ⟨i,_,hi⟩ := cd_mul w hh hh
  obtain ⟨u,_,bc⟩ := cd_mul w (count_mul w hC (count_mul w hj hj jj) ca) hc
  have ci := op_reassociate w ca (aq_quad w jx jx jj xx hi) bc
  have nu := op_within_mul w hc xb (aq_comm w xc (cd_axis w hc)) (aq_comm w bc (cd_axis w hc))
  exact within_trans w nu (op_within_mul w hC (op_mul_limits w hv hh hl hl hi vv) ci cy)

/-- The two orbit comparisons concern the same full power
    dividing the half reading. The exponent in its sum satisfies
    x³ ≤ 36·(2(k+1))² without a threshold or choice of scale. -/
theorem op_tower_bound {A Y L E N C : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hr : CountPrime Q e o r) (hg : rc_count Q e o g)
    (eg : Smaller Q e o e g) (dg : IntrinsicSum Q d g r)
    (pow : rpow_at Q e o r k A) (first : DivisorRead Q e o A h p)
    (pe : IntrinsicSum Q p e n) (zz : IntrinsicSum Q z z n)
    (hq : CountPrime Q e o q) (full : rpow_at Q e o q j Y)
    (nj : ¬ SameRow Q j o) (yz : CountDvd Q e o Y z)
    (scan : DivisorRead Q e o Y i b) (rx : rpow_at Q e o r x b)
    (ke : IntrinsicSum Q k e L) (ll : IntrinsicSum Q L L v)
    (dl : am_mul Q e o d l E) (en : IntrinsicSum Q E e N) (nl : am_mul Q e o N l C)
    (xx : am_mul Q e o x x c) (xc : am_mul Q e o x c u)
    (vv : am_mul Q e o v v y) (cy : am_mul Q e o C y a) : Within Q e o u a := by
  have plus := (an_group w).reversible.toProbeSum.total
  have hd := rc_succ (count_one w) two
  have hl := rc_succ (rc_succ hd three) four
  have hC := count_mul w (rc_succ (count_mul w hd hl dl) en) hl nl
  have hj := rpow_count full
  have hx := rpow_count rx
  have hk := rpow_count pow
  have hL := rc_succ hk ke
  obtain ⟨s,je⟩ := plus j e
  have hs := rc_succ hj je
  obtain ⟨K,ss⟩ := plus s s
  have hK := count_add w hs hs ss
  obtain ⟨T,kk⟩ := plus K K
  obtain ⟨V,te⟩ := plus T e
  obtain ⟨W,_,vk⟩ := cd_mul w (rc_succ (count_add w hK hK kk) te) hK
  have qy := (multiplicity_support w hq ((multiplicity_power w hq full q).1 am_refl)).mpr nj
  have xw := op_orbit_mark w two hr hg eg dg pow first pe zz hq (cd_trans w qy yz)
    full scan rx je nj ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩
    hs (roc_live w hj je) ss kk te vk
  obtain ⟨m,hm,jj⟩ := cd_mul w hj hj
  obtain ⟨B,_,cm⟩ := cd_mul w hC hm
  have xb := op_tower_short w two (op_four w two three four) dl en nl hj nj je ss kk te vk xw jj cm
  obtain ⟨H,_,jx⟩ := cd_mul w hj hx
  have len := op_orbit_length w two hr hq hg eg dg pow first pe zz full scan rx nj yz ke
  exact op_tower_cube w hj hx (count_add w hL hL ll) hC jj cm xb jx
    (op_tower_ratio w hj hx hk ke jx ll len) xx xc vv cy

#print axioms op_tower_cube
#print axioms op_tower_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
