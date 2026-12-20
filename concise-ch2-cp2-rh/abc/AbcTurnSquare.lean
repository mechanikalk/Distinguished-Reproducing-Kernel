import AbcSquareJoin

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a c i j k t u v x y z : X}

/-- The input and output of a Gaussian square with both norm readings. -/
def AbcTurnSquare (Q : X → X → Prop) (e o I c a x y z k : X) : Prop :=
  ∃ U V G H, am_mul Q e o I a U ∧ IntrinsicSum Q c U G ∧
    am_mul Q e o I y V ∧ IntrinsicSum Q x V H ∧
    Gaussian Q e o I G ∧ Gaussian Q e o I H ∧ am_mul Q e o G G H ∧
    NormAt Q e o G z ∧ NormAt Q e o H k

/-- For every turn I, the square of c + Ia has coordinates c² − a² and 2ac.
    Its norm agrees with the square of the original norm. -/
theorem abc_turn_square (w : rw_marked Q e o f M D P) {I : X}
    (turn : Turn Q e o I)
    (ha : rc_count Q e o a) (hc : rc_count Q e o c)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (aa : am_mul Q e o a a u) (cc : am_mul Q e o c c v)
    (ac : am_mul Q e o a c t) (diff : IntrinsicSum Q u x v)
    (sum : IntrinsicSum Q u v z) (dbl : IntrinsicSum Q t t y)
    (xx : am_mul Q e o x x i) (yy : am_mul Q e o y y j)
    (zz : am_mul Q e o z z k) : AbcTurnSquare Q e o I c a x y z k := by
  have law := an_group w
  have rI := turn_axis w turn
  obtain ⟨U,Ia,_⟩ := am_total w rI a
  obtain ⟨G,cU⟩ := law.reversible.toProbeSum.total c U
  have hG : Gaussian Q e o I G := ⟨c,a,U,.inl hc,.inl ha,Ia,cU⟩
  have rG := gaussian_axis w hG
  obtain ⟨H,GG,_⟩ := am_total w rG G
  obtain ⟨V,Iy,_⟩ := am_total w rI y
  have xV : IntrinsicSum Q x V H := by
    obtain ⟨n,en,II⟩ := turn
    obtain ⟨W,nu,_⟩ := am_total w (am_closed w II rI) u
    have UU := aq_quad w II aa Ia Ia nu
    have uW := ad_right w law en am_one_left nu am_zero_left
    have Wv := az_rotate w (an_swap w uW) diff (law.reversible.toProbeSum.zero law.origin x).1
    obtain ⟨T,It,_⟩ := am_total w rI t
    have Uc := am_compose w Ia ac It
    have TT := ag_distrib w dbl It It Iy
    obtain ⟨L,Gc,_⟩ := am_total w rG c
    obtain ⟨R,GU,_⟩ := am_total w rG U
    have vT := ad_right w law cU cc Uc Gc
    have TW := ad_right w law cU (aq_comm w Uc (cd_axis w hc)) UU GU
    exact raq_medial w vT (an_swap w TW) (an_swap w Wv) TT (ag_distrib w cU Gc GU GG)
  have ij := abc_square_join w ha hc aa cc ac diff sum dbl xx yy zz
  exact ⟨U,V,G,H,Ia,cU,Iy,xV,hG,⟨x,y,V,.inl hx,.inl hy,Iy,xV⟩,GG,
    (norm_squares w turn (.inl hc) (.inl ha) Ia cU cc aa (an_swap w sum)).1,
    (norm_squares w turn (.inl hx) (.inl hy) Iy xV xx yy ij).1⟩

#print axioms AbcTurnSquare
#print axioms abc_turn_square
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
