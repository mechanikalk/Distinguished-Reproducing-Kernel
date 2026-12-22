import OPFifthLengthRoot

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

/-- The full F-power reading divides A, hence inherits the return
    of p at length L modulo F². Since its predecessor contains
    exactly one F, the return forces F into L. -/
theorem op_fifth_length_return {F L : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hf : CountPrime Q e o F) (of' : ¬ CountDvd Q e o d F)
    (ff : am_mul Q e o F F g) (hp : CountPrime Q e o p) (pow : rpow_at Q e o p k a)
    (first : DivisorRead Q e o a h b) (base : DivisorRead Q e o m c u)
    (ga : am_mul Q e o g a u) (ke : IntrinsicSum Q k e L)
    (fm : CountDvd Q e o F m) (gb : CountDvd Q e o g b) : CountDvd Q e o F L := by
  obtain ⟨ha,_,hb⟩ := count_read_counts w first.2
  obtain ⟨n,y,x,i,v,l,z,tally,full,_,_,scan,rest,fv,vz⟩ := op_split_read w hf base
  obtain ⟨hy,_,hv⟩ := count_read_counts w scan.2
  have hz := (count_read_counts w rest.2).2.2
  have va := op_nona_length_peel w hf ff ha ga hv fv ⟨z,hz,vz⟩
  obtain ⟨q,pq⟩ := op_local_factor w hp pow hv va
  obtain ⟨r,_,rv⟩ := (rc_cases hv).resolve_left (divisor_prefix_live w hy scan.2 scan.1).2
  obtain ⟨s,hs,fs,miss⟩ := op_sum_predecessor w hf full scan
    ((multiplicity_support w hf tally).mp fm) am_refl rv
  obtain ⟨j,hj,je⟩ := (rc_cases hp.1).resolve_left hp.2.1
  obtain ⟨a',_,pa⟩ := cd_mul w hp.1 ha
  obtain ⟨x',_,jb⟩ := cd_mul w hj hb
  have ex := an_swap w (op_geometric w hp pow first je pa jb)
  obtain ⟨b',hb',gb'⟩ := cd_trans w gb ⟨j,hj,aq_comm w jb (cd_axis w hb)⟩
  have hg := count_mul w hf.1 hf.1 ff
  have ng := aq_live w ff hf.2.1 hf.2.1
  have ae := residue_symm (residue_add_multiple w (count_one w) hg ng hb' gb' ex)
  obtain ⟨z',_,vl,ze⟩ := op_local_iterate w hg ng (rpow_succ pow ke pa) ae pq
  exact op_return_order w two hf of' (rpow_one w (cd_axis w hf.1)) hf.1 hf.2.1
    (cd_self w hf.1) hs miss fs (an_swap w rv) ff vl ze

/-- The square of the root contains F⁴, so the reading B contains
    F² after cancellation in 2m = F²B. -/
theorem op_fifth_length_order {F L : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (hf : CountPrime Q e o F)
    (fe : CongruentCount Q e o l F e) (ff : am_mul Q e o F F g)
    (hp : CountPrime Q e o p) (pl : CongruentCount Q e o l p e)
    (pow : rpow_at Q e o p k a) (first : DivisorRead Q e o a h b)
    (base : DivisorRead Q e o m c u) (hy : rc_count Q e o y)
    (yy : am_mul Q e o y y m)
    (ga : am_mul Q e o g a u) (gb : am_mul Q e o g b z)
    (mm : IntrinsicSum Q m m z) (ke : IntrinsicSum Q k e L) : CountDvd Q e o F L := by
  obtain ⟨pd,of',fd⟩ := op_fifth_length_parity w two three four hf fe
  have hb := (count_read_counts w first.2).2.2
  have fz := cd_trans w (show CountDvd Q e o F g from ⟨F,hf.1,ff⟩) ⟨b,hb,gb⟩
  have fm := (count_euclid w hf pd.1 (count_mul w hy hy yy) ((ri_double w two).mpr mm) fz).resolve_left fd
  have gy := op_fifth_length_root w two three four hf fe ff hp pl pow base hy yy ga fm
  have hg := count_mul w hf.1 hf.1 ff
  obtain ⟨x,_,gg⟩ := cd_mul w hg hg
  have xm := op_pair_dvd w hg hy gy gy gg yy
  have hit := op_unscale w (aq_live w ff hf.2.1 hf.2.1) hg gg gb (cd_add w xm xm mm)
  exact op_fifth_length_return w two hf of' ff hp pow first base ga ke fm hit

#print axioms op_fifth_length_return
#print axioms op_fifth_length_order
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
