import BEnProduct
import BEnYoung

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

/-- Square the first scan at its own endpoint, after adding with signs. -/
def BEnSquare (Q : X → X → Prop) (e o : X) (F : X → X → Prop) (i z : X) : Prop :=
  ∃ p, BOScan Q e o F o i p ∧ am_mul Q e o p p z

/-- The two inequalities travel together. Write P for the first
    scan, A for the second, V for the first scan of the magnitudes,
    E for the sum of P² and W for the sum of |P|. Then
    s E ≤ c V + (s A) P and k W ≤ r i + s E. -/
def BEnAt (Q : X → X → Prop) (e o : X) (F : X → X → Prop)
    (s c k r i v : X) : Prop :=
  ∃ p a g h m x z y u l d j,
    rc_count Q e o g ∧ rc_count Q e o h ∧
    BOScan Q e o F o i p ∧ BOTotal Q e o F i a ∧ Box Q e o p v ∧
    BOScan Q e o (BEnSquare Q e o F) o i g ∧
    BOScan Q e o (BSmSize Q e o (BOScan Q e o F o)) o i h ∧
    am_mul Q e o s a m ∧ am_mul Q e o m p x ∧ am_mul Q e o c v z ∧
    IntrinsicSum Q z x y ∧ am_mul Q e o s g u ∧ Within Q e o u y ∧
    am_mul Q e o k h l ∧ am_mul Q e o r i d ∧ IntrinsicSum Q d u j ∧ Within Q e o l j

theorem ben_begin (w : rw_marked Q e o f M D P)
    (hs : rc_count Q e o s) (hc : rc_count Q e o c)
    (hk : rc_count Q e o k) (hr : rc_count Q e o r)
    (io : SameRow Q i o) (vo : SameRow Q v o) : BEnAt Q e o F s c k r i v := by
  have so := am_zero_right w (cd_axis w hs)
  have oo : IntrinsicSum Q o o o := (rc_add_zero w am_refl).mpr am_refl
  exact ⟨o,o,o,o,o,o,o,o,o,o,o,o,rc_null am_refl,rc_null am_refl,bo_start io am_refl,bo_start io am_refl,
    ⟨o,rc_null am_refl,⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev vo)⟩,.inl am_refl⟩,
    bo_start io am_refl,bo_start io am_refl,so,am_zero_left,
    am_move w (am_zero_right w (cd_axis w hc)) am_refl (am_rev vo) am_refl,
    oo,so,bo_inside w,am_zero_right w (cd_axis w hk),
    am_move w (am_zero_right w (cd_axis w hr)) am_refl (am_rev io) am_refl,oo,bo_inside w⟩

theorem ben_next (w : rw_marked Q e o f M D P)
    {V' : X} (hb : rc_count Q e o b) (hB : rc_count Q e o B) (hc : rc_count Q e o c)
    (bb : am_mul Q e o b b s) (bB : am_mul Q e o b B k) (BB : am_mul Q e o B B r)
    (hi : rc_count Q e o i) (ij : IntrinsicSum Q i e j)
    (old : BEnAt Q e o F s c k r i v)
    (bound : ∀ a m, BOTotal Q e o F i a → am_mul Q e o s a m → Box Q e o m c)
    (step : BSmSize Q e o F j t) (vt : IntrinsicSum Q v t V') :
    BEnAt Q e o F s c k r j V' := by
  have plus := (an_group w).reversible.toProbeSum.total
  have hit := cd_zero w (rc_succ hi ij) (show SameRow Q o o from am_refl)
  have hs := count_mul w hb hb bb
  have hk := count_mul w hb hB bB
  have hr := count_mul w hB hB BB
  obtain ⟨p,a,g,h,m,x,z,y,u,l,d,J,hg₀,hh₀,fp,fa,pv,eg,wh,sa,mp,cv,zx,sg,uy,kh,ri,du,lj⟩ := old
  obtain ⟨ht,t',ft,sign⟩ := step
  have inc : Box Q e o t' t := ⟨t,ht,bo_inside w,sign⟩
  obtain ⟨q,pq⟩ := plus p t'
  have fq : BOScan Q e o F o j q := bo_next hi fp ij (.inl ⟨hit,t',ft,pq⟩)
  have qv := be_plus w pv inc pq vt
  have aligned := bx_box_axis w qv
  obtain ⟨a',aq⟩ := plus a q
  obtain ⟨r',qq,_⟩ := am_total w aligned q
  obtain ⟨g',gg⟩ := plus g r'
  obtain ⟨q',hq',sub,qs⟩ := qv
  have absSq : am_mul Q e o q' q' r' := by
    rcases qs with eq|neg
    · exact am_move w qq eq eq am_refl
    exact bs_neg_sq w qq (an_swap w neg)
  obtain ⟨h',hh⟩ := plus h q'
  obtain ⟨m',sa',_⟩ := am_total w (cd_axis w hs) a'
  obtain ⟨Q',sq,_⟩ := am_total w (cd_axis w hs) q
  have mm := ag_distrib w aq sa sq sa'
  have cap := bound a m fa sa
  obtain ⟨x',mq,_⟩ := am_total w
    (an_sum_axis w (bx_box_axis w cap) (am_closed w sq aligned) mm) q
  obtain ⟨z',cv',_⟩ := am_total w (cd_axis w hc) V'
  obtain ⟨cost,_,ct⟩ := cd_mul w hc ht
  obtain ⟨y',zx'⟩ := plus z' x'
  obtain ⟨u',sg',_⟩ := am_total w (cd_axis w hs) g'
  obtain ⟨fee,sr,_⟩ := am_total w (cd_axis w hs) r'
  have uu := ag_distrib w gg sg sr sg'
  obtain ⟨f₁,f₂,box,ul,hg⟩ := ben_product w cap pq inc qq sr sq mm mp mq ct
  have uy' := ben_shift w uy zx uu (ag_distrib w vt cv ct cv') zx' box ul hg
  obtain ⟨l',kh',_⟩ := am_total w (cd_axis w hk) h'
  obtain ⟨price,_,kq⟩ := cd_mul w hk hq'
  obtain ⟨d',_,rj⟩ := cd_mul w hr (rc_succ hi ij)
  obtain ⟨J',du'⟩ := plus d' u'
  obtain ⟨y₁,rate⟩ := plus r fee
  have dr := ag_distrib w ij ri (am_one_right w (cd_axis w hr)) rj
  have young := ben_young w hb hB hq' qs bB kq BB bb qq sr rate
  exact ⟨q,a',g',h',m',x',z',y',u',l',d',J',
    count_add w hg₀ (count_mul w hq' hq' absSq) gg,count_add w hh₀ hq' hh,fq,
    bo_next hi fa ij (.inl ⟨hit,q,fq,aq⟩),⟨q',hq',sub,qs⟩,
    bo_next hi eg ij (.inl ⟨hit,r',⟨q,fq,qq⟩,gg⟩),
    bo_next hi wh ij (.inl ⟨hit,q',⟨hq',q,fq,qs⟩,hh⟩),
    sa',mq,cv',zx',sg',uy',kh',rj,du',bds_harmonic_add w lj young
      (ag_distrib w hh kh kq kh') (raq_medial w dr uu du rate du')⟩

#print axioms BEnSquare
#print axioms BEnAt
#print axioms ben_begin
#print axioms ben_next
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
