import OPFortLimit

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

variable {F : X}

/-- A prime larger than the width misses every positive gap in the block. -/
theorem op_sift_thin_gap (w : rw_marked Q e o f M D P)
    (pc : CountPrime Q e o c) (mc : Smaller Q e o m c)
    (ym : IntrinsicSum Q y m z) (ha : OPNearHit Q e o F y z c a)
    (hb : OPNearHit Q e o F y z c b) (ab : ¬ SameRow Q a b) :
    ∃ i, rc_count Q e o i ∧ (¬ CountDvd Q e o c i) ∧
      (IntrinsicSum Q a i b ∨ IntrinsicSum Q b i a) := by
  obtain ⟨i,hi,gap⟩ := rc_distance w ha.1 hb.1
  refine ⟨i,hi,?_,gap⟩
  have step {x v : X} (yx : Smaller Q e o y x) (vz : Within Q e o v z)
      (xv : ¬ SameRow Q x v) (xi : IntrinsicSum Q x i v) : ¬ CountDvd Q e o c i := by
    obtain ⟨t,ht,_,yt⟩ := yx
    obtain ⟨k,ti⟩ := (an_group w).reversible.toProbeSum.total t i
    have km := (op_shift w (az_rotate w yt ti xi) ym).mp vz
    have ni : ¬ SameRow Q i o := fun io => xv ((rc_add_zero w io).mp xi)
    exact fun ci => read_no_back w mc (within_trans w (divisor_within w pc.1 ni ci)
      (within_trans w ⟨t,ht,an_swap w ti⟩ km))
  exact gap.elim (step ha.2.1 hb.2.2.1 ab) (step hb.2.1 ha.2.2.1 (fun ba => ab (am_rev ba)))

/-- The prime misses the stride as well as the gap. Factoring
    the difference of the two squares leaves the index sum. -/
theorem op_sift_thin_sum (w : rw_marked Q e o f M D P)
    (hf : rc_count Q e o F) (pc : CountPrime Q e o c) (mc : Smaller Q e o m c)
    (ym : IntrinsicSum Q y m z) (ha : OPNearHit Q e o F y z c a)
    (hb : OPNearHit Q e o F y z c b) (ab : ¬ SameRow Q a b)
    (sum : IntrinsicSum Q a b s) : CountDvd Q e o c s := by
  obtain ⟨i,hi,miss,gap⟩ := op_sift_thin_gap w pc mc ym ha hb ab
  obtain ⟨x,u,n,fa,xx,ue,cn⟩ := ha.2.2.2
  obtain ⟨v,l,j,fb,vv,le,cj⟩ := hb.2.2.2
  have hx := count_mul w hf ha.1 fa
  have hv := count_mul w hf hb.1 fb
  have hs := count_add w ha.1 hb.1 sum
  have free : ¬ CountDvd Q e o c F := fun cf =>
    pc.2.2.1 (op_near_unit w hx xx ue pc.1 (cd_trans w cf ⟨a,ha.1,fa⟩) cn)
  obtain ⟨k,hk,fk⟩ := cd_mul w hf hi
  obtain ⟨t,ht,ft⟩ := cd_mul w hf hs
  obtain ⟨r,hr,kr⟩ := cd_mul w hk ht
  have xv := ag_distrib w sum fa fb ft
  have cr : CountDvd Q e o c r := by
    rcases gap with ai|bi
    · have ur := op_gap_difference w hx hk hv (ag_distrib w ai fa fk fb) (an_swap w xv) xx kr vv
      exact cd_diff w pc.1 hr cn cj (bezout_translate w ur (an_swap w ue) (an_swap w le))
    have lr := op_gap_difference w hv hk hx (ag_distrib w bi fb fk fa) xv vv kr xx
    exact cd_diff w pc.1 hr cj cn (bezout_translate w lr (an_swap w le) (an_swap w ue))
  have ct := (count_euclid w pc hk ht kr cr).resolve_left
    (fun ck => (count_euclid w pc hf hi fk ck).elim free miss)
  exact (count_euclid w pc hf hs ft ct).resolve_left free

/-- Any third hit would put the same prime in an index gap. -/
theorem op_sift_thin_three (w : rw_marked Q e o f M D P)
    (hf : rc_count Q e o F) (pc : CountPrime Q e o c) (mc : Smaller Q e o m c)
    (ym : IntrinsicSum Q y m z) (ha : OPNearHit Q e o F y z c a)
    (hb : OPNearHit Q e o F y z c b) (hg : OPNearHit Q e o F y z c g)
    (ab : ¬ SameRow Q a b) (ag : ¬ SameRow Q a g) (bg : ¬ SameRow Q b g) : False := by
  obtain ⟨s,as'⟩ := (an_group w).reversible.toProbeSum.total a b
  obtain ⟨t,at'⟩ := (an_group w).reversible.toProbeSum.total a g
  have cs := op_sift_thin_sum w hf pc mc ym ha hb ab as'
  have ct := op_sift_thin_sum w hf pc mc ym ha hg ag at'
  obtain ⟨i,hi,miss,gap⟩ := op_sift_thin_gap w pc mc ym hb hg bg
  apply miss
  rcases gap with bi|gi
  · exact cd_diff w pc.1 hi cs ct (bezout_translate w bi as' at')
  exact cd_diff w pc.1 hi ct cs (bezout_translate w gi at' as')

#print axioms op_sift_thin_gap
#print axioms op_sift_thin_sum
#print axioms op_sift_thin_three
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
