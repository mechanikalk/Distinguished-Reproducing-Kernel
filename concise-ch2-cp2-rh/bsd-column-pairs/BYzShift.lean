import BYyModel

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a c k n p r t u v x y : X} {F G : X → X → Prop}

/-- Both strides use only the preceding totals. The first costs c times
    their radius and the second costs one more copy. When that combined
    cost fits inside p, the change fits at precision k for every n. -/
theorem byz_shift (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (out : BOData Q e o G)
    (hp : CountPrime Q e o p) (ha : Whole Q e o a) (rel : BEFilter Q e o p a F G)
    (hc : rc_count Q e o c) (box : Box Q e o a c) (ce : IntrinsicSum Q c e v)
    (hr : rc_count Q e o r) (rv : am_mul Q e o r v u) (save : Within Q e o u p)
    (hk : rc_count Q e o k) (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (earlier : ∀ i u, rc_count Q e o i → Smaller Q e o i n →
      BOTotal Q e o F i u → BEBox Q e o k r i u)
    (orig : BOTotal Q e o F n x) (obs : BOTotal Q e o G n t)
    (td : IntrinsicSum Q t y x) : BEBox Q e o k e n y := by
  have grp := an_group w
  have stride := bk_stride w data hp.1 hp.2.1
  obtain ⟨_,first⟩ := (bo_sum_data w (bo_sum_data w stride)).1 n hn nn
  obtain ⟨_,second⟩ :=
    (bo_sum_data w (bo_sum_data w (bk_stride w stride hp.1 hp.2.1))).1 n hn nn
  obtain ⟨z,_,_,pz,ay,xP,tA⟩ :=
    be_total w data out hp.1 hp.2.1 ha rel hn nn orig first second obs
  obtain ⟨_,yP⟩ := grp.reversible.toProbeSum.total y z
  have eq := grp.cancel (az_rotate w td yP xP) tA am_refl
  obtain ⟨_,hK,pk⟩ := cd_mul w hp.1 hk
  obtain ⟨_,_,pK⟩ := cd_mul w hp.1 hK
  obtain ⟨old,prev⟩ := be_short w data hp.1 hp.2.1 hp.2.2.1 hk hr pk pK hn nn earlier first second
  obtain ⟨_,hC,cr⟩ := cd_mul w hc hr
  have vr := aq_comm w rv (cd_axis w (rc_succ hc ce))
  have diff := be_diff w hK hC hr (be_times w box ay cr old)
    (be_factor w hK pK pz prev) ((ag_rows w am_refl am_refl eq).mp yP)
    (ad_right w grp ce cr am_one_left vr)
  have hx := (bo_sum_data w (bo_sum_data w data)).2.1 n x hn nn orig
  have ht := (bo_sum_data w (bo_sum_data w out)).2.1 n t hn nn obs
  exact be_reduce w hp.1 hp.2.1 hk (count_one w) hn (bpo_diff w hx ht (an_swap w td))
    pk (am_one_right w (cd_axis w hp.1)) (be_more w hn save diff)

#print axioms byz_shift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
