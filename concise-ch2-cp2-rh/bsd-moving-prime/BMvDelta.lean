import BPgReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- If the earlier totals satisfy the bound at scale k, the difference
    caused by removing p costs at most d copies at scale sk. The same
    calculation controls both signs and uses no bound on the new total. -/
theorem bmv_delta (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (out : BOData Q e o G)
    (hp : CountPrime Q e o p) (ha : Whole Q e o a) (rel : BEFilter Q e o p a F G)
    (hd : rc_count Q e o d) (de : IntrinsicSum Q d e s)
    (hc : rc_count Q e o c) (box : Box Q e o a c) (ce : IntrinsicSum Q c e v)
    (sv : am_mul Q e o s v u) (dp : am_mul Q e o d p g) (save : Within Q e o u g)
    (hk : rc_count Q e o k) (hr : rc_count Q e o r)
    (sk : am_mul Q e o s k j) (dr : am_mul Q e o d r l)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (earlier : ∀ i u, rc_count Q e o i → Smaller Q e o i n →
      BOTotal Q e o F i u → BEBox Q e o k r i u)
    (orig : BOTotal Q e o F n x) (new : BOTotal Q e o G n t)
    (td : IntrinsicSum Q t y x) : BEBox Q e o j l n y := by
  have grp := an_group w
  have stride := bk_stride w data hp.1 hp.2.1
  obtain ⟨Y₁,first⟩ := (bo_sum_data w (bo_sum_data w stride)).1 n hn nn
  obtain ⟨Z₁,second⟩ :=
    (bo_sum_data w (bo_sum_data w (bk_stride w stride hp.1 hp.2.1))).1 n hn nn
  obtain ⟨P₁,A₁,H₁,pz,ay,xP,tA⟩ :=
    be_total w data out hp.1 hp.2.1 ha rel hn nn orig first second new
  obtain ⟨B₁,yP⟩ := grp.reversible.toProbeSum.total y P₁
  have BA := grp.cancel (az_rotate w td yP xP) tA am_refl
  obtain ⟨K₁,hK,pk⟩ := cd_mul w hp.1 hk
  obtain ⟨K₂,_,pK⟩ := cd_mul w hp.1 hK
  obtain ⟨old,prev⟩ := be_short w data hp.1 hp.2.1 hp.2.2.1 hk hr pk pK hn nn earlier first second
  obtain ⟨C₁,hC,cr⟩ := cd_mul w hc hr
  obtain ⟨R₁,hR,vr⟩ := cd_mul w (rc_succ hc ce) hr
  have diff := be_diff w hK hC hr (be_times w box ay cr old)
    (be_factor w hK pK pz prev) ((ag_rows w am_refl am_refl BA).mp yP)
    (ad_right w grp ce cr am_one_left vr)
  have hs := rc_succ hd de
  have hl := count_mul w hd hr dr
  obtain ⟨I₁,_,sK⟩ := cd_mul w hs hK
  obtain ⟨U₁,_,sR⟩ := cd_mul w hs hR
  obtain ⟨L₁,_,pl⟩ := cd_mul w hp.1 hl
  have ur := am_compose w sv vr sR
  have gr := am_compose w (aq_comm w dp (cd_axis w hp.1)) dr pl
  have bound := be_mono w hr save (aq_comm w ur (cd_axis w hr)) (aq_comm w gr (cd_axis w hr))
  have hx := (bo_sum_data w (bo_sum_data w data)).2.1 n x hn nn orig
  have ht := (bo_sum_data w (bo_sum_data w out)).2.1 n t hn nn new
  exact be_reduce w hp.1 hp.2.1 (count_mul w hs hk sk) hl hn (bpo_diff w hx ht (an_swap w td))
    (packet_commute w sk pk sK) pl (be_more w hn bound (be_extend w hs sK sR diff))

#print axioms bmv_delta
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
