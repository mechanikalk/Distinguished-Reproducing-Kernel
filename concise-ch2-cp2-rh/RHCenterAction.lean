import RHCenterProjector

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
variable {sign : Bool} {A B C E F G U V W Z : X × X}
variable {R : (X × X) → (X × X) → Prop}

theorem centered_descent (w : rw_marked Q e o f M D P)
    (kz : hs_smul Q e o k Z U) (nk : ¬ SameRow Q k o) :
    CenteredProjection Q e o sign j Z A B ↔ CenteredProjection Q e o sign j U A B := by
  constructor
  · rintro ⟨C,E,p,h⟩
    exact ⟨C,E,(projector_descent w kz nk).mp p,h⟩
  rintro ⟨C,E,p,h⟩
  exact ⟨C,E,(projector_descent w kz nk).mpr p,h⟩

theorem turned_descent (w : rw_marked Q e o f M D P)
    (kz : hs_smul Q e o k Z U) (nk : ¬ SameRow Q k o) :
    TurnProjection Q e o sign j i Z A B ↔ TurnProjection Q e o sign j i U A B := by
  constructor
  · rintro ⟨C,p,h⟩
    exact ⟨C,(centered_descent w kz nk).mp p,h⟩
  rintro ⟨C,p,h⟩
  exact ⟨C,(centered_descent w kz nk).mpr p,h⟩

theorem centered_transport (w : rw_marked Q e o f M D P)
    (law : hs_preserves Q e o sign R) (all : hs_defined Q e R)
    (zu : R Z U) (av : R A V) (bw : R B W)
    (one : CenteredProjection Q e o sign j Z A B) :
    CenteredProjection Q e o sign j U V W := by
  obtain ⟨ra,rb⟩ := centered_axes w one
  obtain ⟨C,E,p,ja,eb,eb'⟩ := one
  have re := am_closed w ja.1 ra
  obtain ⟨F,cf⟩ := all C (an_sum_axis w re rb eb)
  obtain ⟨G,eg⟩ := all E re
  have rigid := hs_preserving_rigid w law all
  exact ⟨F,G,(projector_covariance w law all zu av cf).mp p,
    rigid.2.2.2 A E V G j j ra av eg am_refl ja,
    rigid.2.2.1 E B C G W F re rb eg bw cf eb eb'⟩

theorem turned_transport (w : rw_marked Q e o f M D P)
    (law : hs_preserves Q e o sign R) (all : hs_defined Q e R)
    (zu : R Z U) (av : R A V) (bw : R B W)
    (one : TurnProjection Q e o sign j i Z A B) :
    TurnProjection Q e o sign j i U V W := by
  obtain ⟨C,p,ic⟩ := one
  have rc := (centered_axes w p).2
  obtain ⟨E,ce⟩ := all C rc
  exact ⟨E,centered_transport w law all zu av ce p,
    (hs_preserving_rigid w law all).2.2.2 C B E W i i rc ce bw am_refl ic⟩

/-- The form values at the image certify the domain at the source. -/
theorem centered_domain (w : rw_marked Q e o f M D P)
    (law : hs_preserves Q e o sign R) (zu : R Z U) (av : R A V)
    (two : CenteredProjection Q e o sign j U V W) :
    ∃ d, hs_form Q e o sign Z Z d ∧ ¬ SameRow Q d o ∧ Aligned Q e A.1 ∧ Aligned Q e j := by
  obtain ⟨_,_,⟨d,a,_,uu,nd,vu,_⟩,jv,_⟩ := two
  exact ⟨d,(law zu zu d).mpr uu,nd,(hs_args w ((law av zu a).mpr vu)).1,ad_axis w jv.1⟩

theorem centered_reflect (w : rw_marked Q e o f M D P)
    (law : hs_preserves Q e o sign R) (all : hs_defined Q e R)
    (ce : R C E) (bw : R B W) (rc : Aligned Q e C.1) (rw' : Aligned Q e W.1)
    (agree : SameRow Q E.1 W.1 ∧ SameRow Q E.2 W.2) :
    SameRow Q C.1 B.1 ∧ SameRow Q C.2 B.2 := by
  obtain ⟨a,ww⟩ := hs_total w sign rw' rw' W.2 W.2
  have rb := (hs_args w ((law bw bw a).mpr ww)).1
  exact ((hs_preserving_rigid w law all).2.1 C B E W rc rb ce bw).mpr agree

theorem centered_covariance (w : rw_marked Q e o f M D P)
    (law : hs_preserves Q e o sign R) (all : hs_defined Q e R)
    (zu : R Z U) (av : R A V) (bw : R B W) :
    CenteredProjection Q e o sign j Z A B ↔ CenteredProjection Q e o sign j U V W := by
  refine ⟨centered_transport w law all zu av bw,?_⟩
  intro two
  obtain ⟨d,zz,nd,ra,rj⟩ := centered_domain w law zu av two
  obtain ⟨C,one⟩ := centered_total w zz nd rj A ra
  have rc := (centered_axes w one).2
  obtain ⟨E,ce⟩ := all C rc
  have other := centered_transport w law all zu av ce one
  obtain ⟨cb,cb'⟩ := centered_reflect w law all ce bw rc (centered_axes w two).2
    (centered_single w other two)
  obtain ⟨F,G,p,ja,gc,gc'⟩ := one
  exact ⟨F,G,p,ja,(ag_rows w am_refl cb am_refl).mp gc,(ag_rows w am_refl cb' am_refl).mp gc'⟩

theorem turned_covariance (w : rw_marked Q e o f M D P)
    (law : hs_preserves Q e o sign R) (all : hs_defined Q e R)
    (zu : R Z U) (av : R A V) (bw : R B W) :
    TurnProjection Q e o sign j i Z A B ↔ TurnProjection Q e o sign j i U V W := by
  refine ⟨turned_transport w law all zu av bw,?_⟩
  intro two
  have saved := two
  obtain ⟨_,p,iu⟩ := saved
  obtain ⟨d,zz,nd,ra,rj⟩ := centered_domain w law zu av p
  obtain ⟨C,one⟩ := turned_total w zz nd rj (ad_axis w iu.1) A ra
  have rc := (turned_axes w one).2
  obtain ⟨E,ce⟩ := all C rc
  have other := turned_transport w law all zu av ce one
  obtain ⟨cb,cb'⟩ := centered_reflect w law all ce bw rc (turned_axes w two).2
    (turned_single w other two)
  obtain ⟨F,q,if'⟩ := one
  exact ⟨F,q,am_move w if'.1 am_refl am_refl cb,am_move w if'.2 am_refl am_refl cb'⟩

#print axioms centered_descent
#print axioms turned_descent
#print axioms centered_transport
#print axioms turned_transport
#print axioms centered_domain
#print axioms centered_reflect
#print axioms centered_covariance
#print axioms turned_covariance
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
