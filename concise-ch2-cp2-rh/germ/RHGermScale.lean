import RHGermRemainder


set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- With i = s², k = i² and l = 2E, pass from 2E+kV = 3i to
    8E+k(4V) = 3(2s)². This includes the origin. -/
theorem germ_scale (w : rw_marked Q e o f M D P)
    (ss : am_mul Q e o s s i) (ic : IntrinsicSum Q i i c)
    (cd : IntrinsicSum Q c i d) (rv : Aligned Q e v)
    (kz : am_mul Q e o k v z) (lz : IntrinsicSum Q l z d) :
    ∃ u a b c j n V h, IntrinsicSum Q s s u ∧ am_mul Q e o u u a ∧
      IntrinsicSum Q a a b ∧ IntrinsicSum Q b a c ∧
      IntrinsicSum Q l l j ∧ IntrinsicSum Q j j n ∧
      Aligned Q e V ∧ am_mul Q e o k V h ∧ IntrinsicSum Q n h c := by
  have grp := an_group w
  have add := grp.reversible.toProbeSum.total
  obtain ⟨u,su⟩ := add s s
  obtain ⟨a,ca⟩ := add c c
  obtain ⟨b,ab⟩ := add a a
  have rs := ad_axis w ss
  have ru := an_sum_axis w rs rs su
  obtain ⟨_,us,_⟩ := am_total w ru s
  have uc := am_move w us am_refl am_refl (grp.single (ad_right w grp su ss ss us) ic)
  obtain ⟨_,uu,_⟩ := am_total w ru u
  have ua := am_move w uu am_refl am_refl (grp.single (ag_distrib w su uc uc uu) ca)
  obtain ⟨d',dd⟩ := add d d
  obtain ⟨d'',tot⟩ := add d' d'
  have ba := raq_medial w (raq_medial w cd cd ca ic dd) (raq_medial w cd cd ca ic dd) ab ca tot
  obtain ⟨j,lj⟩ := add l l
  obtain ⟨n,jn⟩ := add j j
  obtain ⟨p,vp⟩ := add v v
  obtain ⟨V,pV⟩ := add p p
  have rp := an_sum_axis w rv rv vp
  obtain ⟨q,kq,_⟩ := am_total w (ad_axis w kz) p
  obtain ⟨h,kh,_⟩ := am_total w (ad_axis w kz) V
  have jq := raq_medial w lz lz lj (ag_distrib w vp kz kz kq) dd
  exact ⟨u,a,b,d'',j,n,V,h,su,ua,ab,ba,lj,jn,an_sum_axis w rp rp pV,
    kh,raq_medial w jq jq jn (ag_distrib w pV kq kq kh) tot⟩

/-- The coefficient survives a change of squared radius by kA.
    All operations and the two multiples of k are witnessed. -/
theorem germ_radius (w : rw_marked Q e o f M D P)
    (ab : IntrinsicSum Q a a b) (bc : IntrinsicSum Q b a c)
    (rv : Aligned Q e v) (kh : am_mul Q e o k v h)
    (nh : IntrinsicSum Q n h c) (x : X) (rx : Aligned Q e x) :
    ∃ i r j d u y, am_mul Q e o k x i ∧ IntrinsicSum Q a i r ∧
      IntrinsicSum Q r r j ∧ IntrinsicSum Q j r d ∧ Aligned Q e u ∧
      am_mul Q e o k u y ∧ IntrinsicSum Q n y d := by
  have add := (an_group w).reversible.toProbeSum.total
  have rk := ad_axis w kh
  obtain ⟨i,ki,_⟩ := am_total w rk x
  obtain ⟨r,ar⟩ := add a i
  obtain ⟨p,xp⟩ := add x x
  obtain ⟨q,pq⟩ := add p x
  obtain ⟨u,vu⟩ := add v q
  obtain ⟨l,kl,_⟩ := am_total w rk p
  obtain ⟨m,km,_⟩ := am_total w rk q
  obtain ⟨y,ky,_⟩ := am_total w rk u
  obtain ⟨j,bj⟩ := add b l
  obtain ⟨d,cd⟩ := add c m
  have rr := raq_medial w ab (ag_distrib w xp ki ki kl) ar ar bj
  have jr := raq_medial w bc (ag_distrib w pq kl ki km) bj ar cd
  exact ⟨i,r,j,d,u,y,ki,ar,rr,jr,
    an_sum_axis w rv (an_sum_axis w (an_sum_axis w rx rx xp) rx pq) vu,ky,
    az_rotate w nh (ag_distrib w vu kh km ky) cd⟩

#print axioms germ_scale
#print axioms germ_radius
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
