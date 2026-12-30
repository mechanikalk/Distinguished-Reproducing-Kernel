import BRcWalk
import BRcGap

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
variable {E₀ : X → Prop}

/-- The correction from two positions back is allowed twice the
    current square bound. This pays for every repeated prime. -/
theorem brc_cost (w : rw_marked Q e o f M D P) {w' : X}
    (data : BOData Q e o G) (out : BOData Q e o H)
    (hp : CountPrime Q e o p)
    (hd : rc_count Q e o d) (de : IntrinsicSum Q d e s)
    (hc : rc_count Q e o c) (box : Box Q e o a c)
    (ce : IntrinsicSum Q c e b) (bv : IntrinsicSum Q b e v)
    (sv : am_mul Q e o s v u) (dp : am_mul Q e o d p g) (save : Within Q e o u g)
    (hk : rc_count Q e o k) (hr : rc_count Q e o r)
    (sk : am_mul Q e o s k j) (dr : am_mul Q e o d r l)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (earlier : ∀ m u, rc_count Q e o m → BENear Q e o p n m →
      BOTotal Q e o G m u → BEBox Q e o k r m u)
    (twice : IntrinsicSum Q r r w')
    (lower : ∀ q m u, am_mul Q e o p p q → rc_count Q e o m →
      BENear Q e o q n m →
      BOTotal Q e o H m u → BEBox Q e o k w' m u)
    (hz : Whole Q e o z)
    (law : ∀ q, am_mul Q e o p p q →
      ∃ y b u v, BKAt Q e o G n p y ∧ BKAt Q e o H n q b ∧
        am_mul Q e o a y u ∧ am_mul Q e o p b v ∧ IntrinsicSum Q z v u) : BEBox Q e o j l n z := by
  have grp := an_group w
  obtain ⟨q,hq,pp⟩ := cd_mul w hp.1 hp.1
  have nq := aq_live w pp hp.2.1 hp.2.1
  obtain ⟨Y₁,Z₁,A₁,P₁,first,second,ay,pz,zP⟩ :=
    law q pp
  obtain ⟨K₁,hK,pk⟩ := cd_mul w hp.1 hk
  obtain ⟨K₂,_,pK⟩ := cd_mul w hp.1 hK
  have old : BEBox Q e o K₁ r n Y₁ := by
    exact be_stride w data hp.1 hp.2.1 hk hr pk hn nn earlier first
  have hw := count_add w hr hr twice
  have prev : BEBox Q e o K₂ w' n Z₁ := by
    exact be_stride w out hq nq hk hw (am_compose w pp pk pK) hn nn (fun _ _ => lower q _ _ pp) second
  obtain ⟨B₁,_,br⟩ := cd_mul w (rc_succ hc ce) hr
  obtain ⟨C₁,hC,cr⟩ := cd_mul w hc hr
  obtain ⟨R₁,hR,vr⟩ := cd_mul w (rc_succ (rc_succ hc ce) bv) hr
  have bc := ad_right w grp ce cr am_one_left br
  have diff := be_diff w hK hC hw (be_times w box ay cr old)
    (be_factor w hK pK pz prev) zP
    (az_rotate w bc twice (ad_right w grp bv br am_one_left vr))
  have hs := rc_succ hd de
  have hl := count_mul w hd hr dr
  obtain ⟨I₁,_,sK⟩ := cd_mul w hs hK
  obtain ⟨U₁,_,sR⟩ := cd_mul w hs hR
  obtain ⟨L₁,_,pl⟩ := cd_mul w hp.1 hl
  have ur := am_compose w sv vr sR
  have gr := am_compose w (aq_comm w dp (cd_axis w hp.1)) dr pl
  have bound := be_mono w hr save (aq_comm w ur (cd_axis w hr)) (aq_comm w gr (cd_axis w hr))
  exact be_reduce w hp.1 hp.2.1 (count_mul w hs hk sk) hl hn hz
    (packet_commute w sk pk sK) pl (be_more w hn bound (be_extend w hs sK sR diff))

#print axioms brc_cost
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
