import OPTowerDouble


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


/-- For j at least two the bound 36j² fits in j^8. The
    factor nine is bounded by j^4 and four by j². -/
theorem op_tower_eight {E N C : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (dl : am_mul Q e o d l E) (tt : am_mul Q e o t t N) (nl : am_mul Q e o N l C)
    (hj : rc_count Q e o j) (dj : Within Q e o d j)
    (jj : am_mul Q e o j j a) (ca : am_mul Q e o C a b) :
    ∃ v, rpow_at Q e o j E v ∧ Within Q e o b v := by
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have ha := count_mul w hj hj jj
  have dd := op_four w two three four
  have la := op_mul_limits w hj hd dj dj dd jj
  have ta := within_trans w ⟨e,count_one w,four⟩ la
  obtain ⟨u,hu,aa⟩ := cd_mul w ha ha
  obtain ⟨v,_,uu⟩ := cd_mul w hu hu
  have nu := op_mul_limits w ha ht ta ta tt aa
  have jd := rpow_succ (rpow_one w (cd_axis w hj)) two jj
  have jl := (rpow_add_iff w jd jd ((ri_double w two).mp dd)).mpr aa
  obtain ⟨m,_,ma⟩ := cd_mul w hl ha
  have mu := op_within_mul w ha la (aq_comm w ma (cd_axis w ha)) aa
  exact ⟨v,(rpow_add_iff w jl jl ((ri_double w two).mp dl)).mpr uu,
    op_mul_limits w hu (count_mul w hl ha ma) nu mu (op_reassociate w nl ma ca) uu⟩

/-- Reading q in the half already bounds x by a fixed power
    of j. No bound on the first exponent k is needed here. -/
theorem op_tower_height {A Y E : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (dl : am_mul Q e o d l E) (hr : CountPrime Q e o r) (hg : rc_count Q e o g)
    (eg : Smaller Q e o e g) (dg : IntrinsicSum Q d g r)
    (pow : rpow_at Q e o r k A) (first : DivisorRead Q e o A h p)
    (pe : IntrinsicSum Q p e n) (zz : IntrinsicSum Q z z n)
    (hq : CountPrime Q e o q) (qz : CountDvd Q e o q z) (full : rpow_at Q e o q j Y)
    (nj : ¬ SameRow Q j o) (dj : Within Q e o d j)
    (scan : DivisorRead Q e o Y i b) (rx : rpow_at Q e o r x b) :
    ∃ v, rpow_at Q e o j E v ∧ Within Q e o x v := by
  have plus := (an_group w).reversible.toProbeSum.total
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  obtain ⟨N,hN,tt⟩ := cd_mul w ht ht
  obtain ⟨C,hC,nl⟩ := cd_mul w hN (rc_succ ht four)
  have en := op_nona_eight w two three four tt dl
  have hj := rpow_count full
  obtain ⟨s,je⟩ := plus j e
  have hs := rc_succ hj je
  obtain ⟨K,ss⟩ := plus s s
  have hK := count_add w hs hs ss
  obtain ⟨T,kk⟩ := plus K K
  obtain ⟨V,te⟩ := plus T e
  obtain ⟨W,_,vk⟩ := cd_mul w (rc_succ (count_add w hK hK kk) te) hK
  have xw := op_orbit_mark w two hr hg eg dg pow first pe zz hq qz
    full scan rx je nj ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩
    hs (roc_live w hj je) ss kk te vk
  obtain ⟨m,hm,jj⟩ := cd_mul w hj hj
  obtain ⟨B,_,cm⟩ := cd_mul w hC hm
  have xb := op_tower_short w two (op_four w two three four) dl en nl hj nj je ss kk te vk xw jj cm
  obtain ⟨v,jv,bv⟩ := op_tower_eight w two three four dl tt nl hj dj jj cm
  exact ⟨v,jv,within_trans w xb bv⟩

#print axioms op_tower_eight
#print axioms op_tower_height
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
