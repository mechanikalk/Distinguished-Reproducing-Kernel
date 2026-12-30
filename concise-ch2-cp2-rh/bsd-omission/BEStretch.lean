import BEBox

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- A square pays for two copies of the spacing. -/
theorem be_stretch (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (hi : rc_count Q e o i)
    (hn : rc_count Q e o n) (hr : rc_count Q e o r)
    (pk : am_mul Q e o p k j) (pj : am_mul Q e o p j l)
    (pi' : am_mul Q e o p i b) (bn : Within Q e o b n)
    (box : BEBox Q e o k r i u) : BEBox Q e o l r n u := by
  obtain ⟨s,hs,pr⟩ := cd_mul w hp hr
  obtain ⟨t,_,ps⟩ := cd_mul w hp hs
  obtain ⟨x,d,y,lx,ii,td,obs⟩ := be_extend w hp pj ps (be_extend w hp pk pr box)
  have hb := count_mul w hp hi pi'
  obtain ⟨a,_,pp⟩ := cd_mul w hp hp
  obtain ⟨c,hc,bb⟩ := cd_mul w hb hb
  obtain ⟨v,hv,nn⟩ := cd_mul w hn hn
  obtain ⟨z,_,rv⟩ := cd_mul w hr hv
  have ad := aq_quad w pi' pi' pp ii bb
  have ra := am_compose w pp pr ps
  obtain ⟨g,_,rc⟩ := cd_mul w hr hc
  have eq := am_congr w td (am_compose w (aq_comm w ra (cd_axis w hr)) ad rc) am_refl am_refl
  exact ⟨x,v,z,lx,nn,rv,be_extent w (be_mono w hr (be_both w hb hn bn bb nn)
    (am_move w rc am_refl am_refl (am_rev eq)) rv) obs⟩

/-- Interpolation spends exactly one of the two copies, including at
    endpoints that are not multiples of the spacing. -/
theorem be_mix (w : rw_marked Q e o f M D P) (hp : rc_count Q e o p)
    (np : ¬ SameRow Q p o) (hj : rc_count Q e o j) (hr : rc_count Q e o r)
    (hn : rc_count Q e o n) (hv : Whole Q e o v) (pj : am_mul Q e o p j l)
    (hs : rc_count Q e o s) (ht : rc_count Q e o t) (st : IntrinsicSum Q s t p)
    (hA : BEBox Q e o l r n A) (hB : BEBox Q e o l r n B)
    (sa : am_mul Q e o s A a) (tb : am_mul Q e o t B b)
    (ab : IntrinsicSum Q a b v) : BEBox Q e o j r n v := by
  obtain ⟨x,hx,sr⟩ := cd_mul w hs hr
  obtain ⟨y,hy,tr⟩ := cd_mul w ht hr
  obtain ⟨z,_,pr⟩ := cd_mul w hp hr
  exact be_reduce w hp np hj hr hn hv pj pr
    (be_add w (count_mul w hp hj pj) hx hy (be_times w (be_self w hs) sa sr hA)
      (be_times w (be_self w ht) tb tr hB) ab (ad_right w (an_group w) st sr tr pr))

/-- Endpoints which can appear in either half of the interpolation. -/
def BENear (Q : X → X → Prop) (e o p n i : X) : Prop :=
  ∃ b c d, am_mul Q e o p i b ∧ Within Q e o b n ∧
    IntrinsicSum Q b p c ∧ IntrinsicSum Q c p d ∧ Within Q e o n d

theorem be_stride (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o)
    (hk : rc_count Q e o k) (hr : rc_count Q e o r) (pk : am_mul Q e o p k j)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (test : ∀ i u, rc_count Q e o i → BENear Q e o p n i →
      BOTotal Q e o F i u → BEBox Q e o k r i u)
    (obs : BKAt Q e o F n p v) : BEBox Q e o j r n v := by
  obtain ⟨i,q,h,s,t,A,B,a,b,_,hi,iq,⟨hq,hh,⟨g,hg,_,hg'⟩,d,pq,dh⟩,he,hs,st,old,cur,
    _,_,_,sa,tb,ab⟩ := bk_interpolate w data hp np hn obs
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨x,dp⟩ := plus d p
  obtain ⟨y,xp⟩ := plus x p
  have nx : Within Q e o n x := ⟨g,hg,defect_assoc w dh hg' dp⟩
  have dn : Within Q e o d n := ⟨h,hh,dh⟩
  have near : BENear Q e o p n q :=
    ⟨d,x,y,pq,dn,dp,xp,within_trans w nx ⟨p,hp,xp⟩⟩
  have hj := count_mul w hp hk pk
  obtain ⟨l,_,pj⟩ := cd_mul w hp hj
  have out := bo_sum_data w (bo_sum_data w (bk_stride w data hp np))
  refine be_mix w hp np hj hr hn (out.2.1 n v hn nn obs) pj hs (rc_succ hh he) st ?_
    (be_stretch w hp hq hn hr pk pj pq dn (test q B hq near cur)) sa tb ab
  rcases iq with ⟨io,qo⟩|ie
  · have pi' := am_move w pq am_refl (am_trans qo (am_rev io)) am_refl
    exact be_stretch w hp hi hn hr pk pj pi' dn (test i A hi
      ⟨d,x,y,pi',dn,dp,xp,within_trans w nx ⟨p,hp,xp⟩⟩ old)
  obtain ⟨z,_,pi'⟩ := cd_mul w hp hi
  have zp := ag_distrib w ie pi' (am_one_right w (cd_axis w hp)) pq
  have zn := within_trans w ⟨p,hp,zp⟩ dn
  exact be_stretch w hp hi hn hr pk pj pi' zn
    (test i A hi ⟨z,d,x,pi',zn,zp,dp,nx⟩ old)

#print axioms be_stretch
#print axioms be_mix
#print axioms BENear
#print axioms be_stride
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
