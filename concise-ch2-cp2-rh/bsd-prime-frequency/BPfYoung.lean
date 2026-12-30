import BEnReturn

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

/-- When x ≤ y, the increase from x² to xy is at most the increase
    from xy to y². Both use the same count witnessing the gap. -/
theorem bpf_square_step (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y) (le : Within Q e o x y)
    (xx : am_mul Q e o x x a) (yy : am_mul Q e o y y b) (xy : am_mul Q e o x y c)
    (cc : IntrinsicSum Q c c u) (ab : IntrinsicSum Q a b v) : Within Q e o u v := by
  obtain ⟨d,hd,gap⟩ := le
  obtain ⟨r,_,xd⟩ := cd_mul w hx hd
  obtain ⟨s,_,yd⟩ := cd_mul w hy hd
  have ar := ag_distrib w gap xx xd xy
  have cs := ag_distrib w gap (aq_comm w xy (cd_axis w hy)) yd yy
  have rs := be_mono w hd ⟨d,hd,gap⟩ (aq_comm w xd (cd_axis w hd)) (aq_comm w yd (cd_axis w hd))
  obtain ⟨t,ac⟩ := (an_group w).reversible.toProbeSum.total a c
  exact bds_harmonic_add w (bo_inside w) rs (bp_swap w ar cc ac) (defect_assoc w ac cs ab)

theorem bpf_twice (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (xx : am_mul Q e o x x a) (yy : am_mul Q e o y y b) (xy : am_mul Q e o x y c)
    (cc : IntrinsicSum Q c c u) (ab : IntrinsicSum Q a b v) : Within Q e o u v := by
  obtain ⟨d,hd,lo|hi⟩ := rc_distance w hx hy
  · exact bpf_square_step w hx hy ⟨d,hd,lo⟩ xx yy xy cc ab
  exact bpf_square_step w hy hx ⟨d,hd,hi⟩ yy xx (aq_comm w xy (cd_axis w hy)) cc (an_swap w ab)

/-- Split N into y and the remaining count. The first part uses xy ≤ dN.
    On the remaining part use 2s(nx) ≤ s² + (nx)². -/
theorem bpf_young (w : rw_marked Q e o f M D P)
    (hs : rc_count Q e o s) (hn : rc_count Q e o n) (hd : rc_count Q e o d) (hN : rc_count Q e o N)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y) (yn : Within Q e o y N)
    (xy : am_mul Q e o x y a) (dn : am_mul Q e o d N b) (ab : Within Q e o a b)
    (ss : am_mul Q e o s s c) (nn : am_mul Q e o n N m) (nm : am_mul Q e o n m i)
    (sm : am_mul Q e o s m j) (jj : IntrinsicSum Q j j k) (kd : am_mul Q e o k d l)
    (cn : am_mul Q e o c N p) (lp : IntrinsicSum Q l p r) (cy : am_mul Q e o c y u)
    (kx : am_mul Q e o k x v) (uv : IntrinsicSum Q u v z)
    (xx : am_mul Q e o x x q) (iq : am_mul Q e o i q g) (rg : IntrinsicSum Q r g h) :
    Within Q e o z h := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have hm := count_mul w hn hN nn
  have hj := count_mul w hs hm sm
  have hc := count_mul w hs hs ss
  obtain ⟨t,ht,nx⟩ := cd_mul w hn hx
  obtain ⟨m',hm',n2⟩ := cd_mul w hn hn
  obtain ⟨T,hT,mq⟩ := cd_mul w hm' (count_mul w hx hx xx)
  have tt := rr_square_product w n2 xx nx mq
  have N2 := packet_commute w n2 (aq_comm w nn (cd_axis w hN)) nm
  obtain ⟨B,hB,st⟩ := cd_mul w hs ht
  obtain ⟨A,BB⟩ := plus B B
  obtain ⟨C',cT⟩ := plus c T
  have hA := count_add w hB hB BB
  have hC := count_add w hc hT cT
  have young := bpf_twice w hs ht ss tt st BB cT
  obtain ⟨f',hf,sn⟩ := cd_mul w hs hn
  have snn := am_compose w sn nn sm
  obtain ⟨v',_,jx⟩ := cd_mul w hj hx
  obtain ⟨f₂,_,Ns⟩ := cd_mul w hN hs
  have Ns_n := am_compose w Ns sn (aq_comm w snn (cd_axis w hN))
  have nB := bhc_assoc w Ns st (bhc_assoc w Ns_n nx jx)
  obtain ⟨v₁,_,mul⟩ := cd_mul w hN hA
  have nA := am_move w mul am_refl am_refl
    (grp.single (ag_distrib w BB nB nB mul) (ad_right w grp jj jx jx kx))
  obtain ⟨l',_,jd⟩ := cd_mul w hj hd
  obtain ⟨b',_,By⟩ := cd_mul w hB hy
  have small := be_mono w hf ab (bhc_assoc w (am_compose w sn nx st) xy By)
    (bhc_assoc w snn (aq_comm w dn (cd_axis w hN)) jd)
  obtain ⟨a',_,Ay⟩ := cd_mul w hA hy
  have al := bds_harmonic_add w small small
    (ad_right w grp BB By By Ay) (ad_right w grp jj jd jd kd)
  obtain ⟨d',hd',gap⟩ := yn
  obtain ⟨d₁,_,cd⟩ := cd_mul w hc hd'
  obtain ⟨d₂,_,Td⟩ := cd_mul w hT hd'
  obtain ⟨d₃,_,Ad⟩ := cd_mul w hA hd'
  obtain ⟨d₄,_,Cd⟩ := cd_mul w hC hd'
  have up := ag_distrib w gap cy cd cn
  have av := ag_distrib w gap Ay Ad (aq_comm w nA (cd_axis w hA))
  have rem := be_mono w hd' young (aq_comm w Ad (cd_axis w hd')) (aq_comm w Cd (cd_axis w hd'))
  have dg := be_mono w hT ⟨y,hy,an_swap w gap⟩ Td
    (aq_comm w (bhc_assoc w N2 mq iq) (cd_axis w hT))
  obtain ⟨D',d1g⟩ := plus d₁ g
  have pay := within_trans w rem (bds_harmonic_add w (bo_inside w) dg
    (ad_right w grp cT cd Td Cd) d1g)
  obtain ⟨L',ud⟩ := plus u d₃
  obtain ⟨R',pg⟩ := plus p g
  have lr := bds_harmonic_add w (bo_inside w) pay ud (az_rotate w up d1g pg)
  exact bds_harmonic_add w lr al (defect_assoc w ud (an_swap w av) uv)
    (an_swap w (az_rotate w lp pg rg))

#print axioms bpf_square_step
#print axioms bpf_twice
#print axioms bpf_young
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
