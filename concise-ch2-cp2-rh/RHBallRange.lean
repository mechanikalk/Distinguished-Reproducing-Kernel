import RHTwoPoint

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

variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool}
variable {A B C E F G H I J N R S T U V W Y Z : X}

/-- The normalized pair reading is at least one, with the exact
    equality case on the open ball. -/
theorem ball_minimum (w : rw_marked Q e o f M D P)
    (bx : rball Q e o x) (by' : rball Q e o y)
    (h : hs_read Q e o false e x e y q t) :
    ∃ g, IntrinsicSum Q e g t ∧ ro_real_square Q e o g ∧
      (SameRow Q g o ↔ SameRow Q x y) := by
  have rt := am_star_axis w (hs_laws w h).2.2.1
  obtain ⟨i,j,a,b,r,s,xx,yy,xy,yx,ij,ab,nr,div,_⟩ := h
  obtain ⟨l,rl,nl,zero⟩ := ball_cauchy w bx xx yy xy yx ij ab
  have pos := ro_times w ((hs_ball w xx).mp bx) ((hs_ball w yy).mp by') ij
  have rr := am_star_axis w (ro_self w pos.1)
  have tr := (hs_div_exact w rr nr).mp div
  obtain ⟨g,eg⟩ := (an_group w).reversible.onto e t
  obtain ⟨m,gr,_⟩ := am_total w (az_diff_axis w am_unit rt eg) r
  have eq := (an_group w).cancel (ad_right w (an_group w) eg am_one_left gr tr) rl am_refl
  have gl := am_move w gr am_refl am_refl eq
  exact ⟨g,eg,ro_quot w pos.1 nl nr gl,
    fun z => zero.mp ((am_zero w gl).mpr (.inl z)),
    fun z => ((am_zero w gl).mp (zero.mpr z)).resolve_right nr⟩

/-- Every allowed squared modulus t occurs already against the origin.
    The other point is on the recovered scalar axis with norm 1−1/t. -/
theorem ball_range (w : rw_marked Q e o f M D P) :
    (∃ g, IntrinsicSum Q e g t ∧ ro_real_square Q e o g) ↔
      ∃ x q, rball Q e o o ∧ rball Q e o x ∧ hs_read Q e o false e o e x q t := by
  constructor
  · rintro ⟨g,eg,ng⟩
    have pt := ro_rise w ng (ro_unit w) (an_swap w eg)
    obtain ⟨d,rd,nd,_,td,_⟩ := am_inverse w (am_star_axis w (ro_self w pt.1)) pt.2
    obtain ⟨n,dn,⟨x,fixed,sq⟩,_⟩ := inverse_loss w (ro_unit w) am_one_left td eg ng
    have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
    have oo : hs_pair Q e o false e o e o e :=
      (hs_affine w).mpr ⟨o,o,ap_zero w o,(zero o).1,(zero e).2⟩
    have ox : hs_pair Q e o false e o e x e :=
      (hs_affine w).mpr ⟨o,o,ap_zero w x,(zero o).1,(zero e).2⟩
    obtain ⟨v,nv⟩ := (an_group w).reversible.onto n o
    have xx : hs_pair Q e o false e x e x d :=
      (hs_affine w).mpr ⟨n,v,norm_pair_axis w ⟨x,fixed,sq⟩,nv,ro_back w dn nv⟩
    obtain ⟨q,tq⟩ := (an_group w).reversible.onto t e
    exact ⟨x,q,(hs_ball w oo).mpr (ro_unit w),(hs_ball w xx).mpr (inverse_positive w pt td),
      e,d,e,e,d,e,oo,xx,ox,hs_swap w ox am_star_one,am_one_left,am_one_left,nd,
      (hs_div_exact w rd nd).mpr td,an_swap w tq⟩
  rintro ⟨x,q,bo,bx,read⟩
  obtain ⟨g,eg,ng,_⟩ := ball_minimum w bo bx read
  exact ⟨g,eg,ng⟩

#print axioms ball_minimum
#print axioms ball_range
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
