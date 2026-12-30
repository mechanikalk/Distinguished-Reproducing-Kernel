import BMcPair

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

/-- The loss itself reaches at least k squares at arbitrarily late cuts. -/
def BMcCancel (Q : X → X → Prop) (e o : X) (G : X → X → Prop) (k : X) : Prop :=
  ∀ b, rc_count Q e o b →
    ∃ m r s c a y, rc_count Q e o m ∧ ¬ SameRow Q m o ∧ Within Q e o b m ∧
      BClLoss Q e o G m r s c ∧ am_mul Q e o m m a ∧ am_mul Q e o k a y ∧ Within Q e o y c

/-- A negative entry at a divisor of d reverses the signs on the
    surviving indices. Budget d² for the change of endpoint. -/
theorem bmc_save (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o) (ad : CountDvd Q e o a d)
    (ax : G a x) (neg : Smaller Q e o x o)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (dd : am_mul Q e o d d q)
    (hk : rc_count Q e o k) (kq : am_mul Q e o k q l)
    (peaks : BMcJoint Q e o G d l) : BMcCancel Q e o G k := by
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  obtain ⟨p,hp,aa⟩ := cd_mul w ha ha
  have pq := be_both w ha hd (divisor_within w ha nd ad) aa dd
  intro b hb
  obtain ⟨n,u,_,_,r,y,z,hn,nn,bn,cost,rr,lr,yr,zu,_⟩ := peaks.2 a ha na ad b hb
  obtain ⟨m,hm,an'⟩ := cd_mul w ha hn
  have nm := aq_live w an' na nn
  have bm := within_trans w bn (divisor_within w hn nm ⟨a,ha,aq_comm w an' (cd_axis w hn)⟩)
  obtain ⟨s,v,c,loss⟩ := bcl_exact w data hm nm
  have uc := bng_rough w hA hB mask path ha na ax neg hn nn an' cost.1 loss
  have hr := count_mul w hn hn rr
  obtain ⟨t,ht,pr⟩ := cd_mul w hp hr
  obtain ⟨g,_,qr⟩ := cd_mul w (count_mul w hd hd dd) hr
  have tg := be_mono w hr pq (aq_comm w pr (cd_axis w hr)) (aq_comm w qr (cd_axis w hr))
  obtain ⟨j,_,kt⟩ := cd_mul w hk ht
  have jy := be_mono w hk tg kt (bhc_assoc w kq qr lr)
  exact ⟨m,s,v,c,t,j,hm,nm,bm,loss,rr_square_product w aa rr an' pr,kt,
    within_trans w jy (within_trans w ⟨r,hr,yr⟩ (within_trans w zu uc))⟩

/-- One negative entry at the later depth suffices. No rate of
    decay and no sign condition at the earlier depth are needed. -/
theorem bmc_cancel (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (other : BORepeat Q e o (BUCoeff Q e o A B h) j H)
    (ij : Smaller Q e o i j)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (dx : H d x) (neg : Smaller Q e o x o)
    (hk : rc_count Q e o k) : BMcCancel Q e o G k ∨ BMcCancel Q e o H k := by
  have diff : ¬ SameRow Q i j := fun same => read_no_back w ij
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev same)⟩
  obtain ⟨r,hr,_,ir⟩ := ij
  obtain ⟨q,hq,dd⟩ := cd_mul w hd hd
  obtain ⟨l,hl,kq⟩ := cd_mul w hk hq
  rcases bmc_pair w hA hB mask nh path other diff hd nd hl with first|last
  · obtain ⟨a,y,ha,na,ad,ay,earlier⟩ :=
      bul_down w (bu_reading w hA hB mask).1 other path ⟨r,hr,ir⟩ hd nd dx neg
    exact .inl (bmc_save w hA hB mask path ha na ad ay earlier hd nd dd hk kq first)
  exact .inr (bmc_save w hA hB mask other hd nd (cd_self w hd) dx neg hd nd dd hk kq last)

#print axioms BMcCancel
#print axioms bmc_save
#print axioms bmc_cancel
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
