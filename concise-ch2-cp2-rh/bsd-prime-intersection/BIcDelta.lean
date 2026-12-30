import BSxReturn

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

/-- Both strides in the exact change need only the earlier totals
    at indices m with p m ≤ n. Intersecting several such changes can
    therefore divide the endpoint by each of their spacings in turn. -/
theorem bic_delta (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (out : BOData Q e o H)
    (hp : CountPrime Q e o p) (ha : Whole Q e o a) (rel : BEFilter Q e o p a G H)
    (hd : rc_count Q e o d) (de : IntrinsicSum Q d e s)
    (hc : rc_count Q e o c) (box : Box Q e o a c) (ce : IntrinsicSum Q c e v)
    (sv : am_mul Q e o s v u) (dp : am_mul Q e o d p g) (save : Within Q e o u g)
    (hk : rc_count Q e o k) (hr : rc_count Q e o r)
    (sk : am_mul Q e o s k j) (dr : am_mul Q e o d r l)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (earlier : ∀ m u v, rc_count Q e o m → am_mul Q e o p m v → Within Q e o v n →
      BOTotal Q e o G m u → BEBox Q e o k r m u)
    (orig : BOTotal Q e o G n x) (new : BOTotal Q e o H n y)
    (yz : IntrinsicSum Q y z x) : BEBox Q e o j l n z := by
  have grp := an_group w
  obtain ⟨q,hq,pp⟩ := cd_mul w hp.1 hp.1
  have nq := aq_live w pp hp.2.1 hp.2.1
  have pq := divisor_within w hp.1 nq ⟨p,hp.1,pp⟩
  obtain ⟨Y₁,Z₁,A₁,P₁,first,second,ay,pz,zP⟩ :=
    bsx_change w data out hp ha rel pp hn nn orig new yz
  obtain ⟨K₁,hK,pk⟩ := cd_mul w hp.1 hk
  obtain ⟨K₂,_,pK⟩ := cd_mul w hp.1 hK
  have old : BEBox Q e o K₁ r n Y₁ := by
    refine be_stride w data hp.1 hp.2.1 hk hr pk hn nn ?_ first
    rintro m b hm ⟨t,_,_,pm,tn,_⟩
    exact earlier m b t hm pm tn
  have prev : BEBox Q e o K₂ r n Z₁ := by
    refine be_stride w data hq nq hk hr (am_compose w pp pk pK) hn nn ?_ second
    rintro m b hm ⟨t,_,_,qm,tn,_⟩
    obtain ⟨i,_,pm⟩ := cd_mul w hp.1 hm
    have it := be_mono w hm pq (aq_comm w pm (cd_axis w hm)) (aq_comm w qm (cd_axis w hm))
    exact earlier m b i hm pm (within_trans w it tn)
  obtain ⟨C₁,hC,cr⟩ := cd_mul w hc hr
  obtain ⟨R₁,hR,vr⟩ := cd_mul w (rc_succ hc ce) hr
  have diff := be_diff w hK hC hr (be_times w box ay cr old)
    (be_factor w hK pK pz prev) zP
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
  have ht := (bo_sum_data w (bo_sum_data w out)).2.1 n y hn nn new
  exact be_reduce w hp.1 hp.2.1 (count_mul w hs hk sk) hl hn (bpo_diff w hx ht (an_swap w yz))
    (packet_commute w sk pk sK) pl (be_more w hn bound (be_extend w hs sK sR diff))

#print axioms bic_delta
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
