import RHWeakColumns
import RHWeakLine
import RHProbeWalk

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}

variable {A B C E G H I J N U V W Y Z : X}

variable {B₁ B₂ B₃ : X → X → X → Prop}
variable {ξ η μ ν α β γ δ : X}
variable {T T' : X → X → (X → X → X → Prop) → Prop}

/-- The action on a trial with blank initial value and arbitrary
    boundary h is the scaled second column. -/
theorem weak_second (w : rw_marked Q e o f M D P)
    (rep : RepresentsForm Q e o q u k v g T)
    (rh : Aligned Q e h) (rx : Aligned Q e x) (rj : Aligned Q e j)
    (fst : T o x B₁) (read : BoundaryRead Q e o B₁ h j)
    (qx : am_mul Q e o q x U) (qj : am_mul Q e o q j H) :
    am_mul Q e o h v U ∧ am_mul Q e o h g H := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨⟨_,_,ou,hv,add⟩,⟨_,_,ok,hg,sum⟩⟩ :=
    rep o h h x j U H B₁ (am_null w) rh (zero h).1 rx rj fst read qx qj
  have lo := (am_zero w ou).mpr (.inl am_refl)
  have ro := (am_zero w ok).mpr (.inl am_refl)
  exact ⟨am_move w hv am_refl am_refl ((rc_add_zero w lo).mp (an_swap w add)),
    am_move w hg am_refl am_refl ((rc_add_zero w ro).mp (an_swap w sum))⟩

/-- When the same string is traversed twice, the position after the
    first pass times the trace equals q times the final position.
    No cancellation at a possible zero of the first pass is used. -/
theorem weak_double_position (w : rw_marked Q e o f M D P) (nq : ¬ SameRow Q q o)
    (rep : RepresentsForm Q e o q u k v g T) (rv : Aligned Q e v)
    (diag : Diagonal Q u v g t)
    (rh : Aligned Q e h) (rx : Aligned Q e x) (rj : Aligned Q e j)
    (ry : Aligned Q e y) (rl : Aligned Q e l)
    (fst : T o x B₁) (snd : T x y B₂)
    (one : BoundaryRead Q e o B₁ h j) (two : BoundaryRead Q e o B₂ j l)
    (qx : am_mul Q e o q x U) (qy : am_mul Q e o q y Y) :
    am_mul Q e o x t Y := by
  have grp := an_group w
  have rq := ad_axis w qx
  obtain ⟨H,qj,_⟩ := am_total w rq j
  obtain ⟨hv,hg⟩ := weak_second w rep rh rx rj fst one qx qj
  obtain ⟨b,xb⟩ := grp.reversible.onto x j
  have rb := az_diff_axis w rx rj xb
  obtain ⟨J,ql,_⟩ := am_total w rq l
  obtain ⟨act,_⟩ := rep x b j y l Y J B₂ rx rb xb ry rl snd two qy ql
  obtain ⟨B,qb,_⟩ := am_total w rq b
  obtain ⟨c,cg,tc⟩ := diag
  obtain ⟨a,ca,_⟩ := grp.inverse c
  have va := ro_back w (an_swap w cg) ca
  have ua := ro_back w tc ca
  obtain ⟨A,ha,_⟩ := am_total w rh a
  have aB := grp.cancel (ag_distrib w va hv ha hg) (ag_distrib w xb qx qb qj) am_refl
  have hB := am_move w ha am_refl am_refl aB
  obtain ⟨L,qY,_⟩ := am_total w rq Y
  obtain ⟨m,n,Uu,Bv,add⟩ := combine_scale w act qx qb qY
  obtain ⟨E,va',_⟩ := am_total w rv a
  have Ua := am_compose w hv va' (packet_commute w va' hB (aq_comm w Bv rv))
  obtain ⟨s,xt,_⟩ := am_total w rx t
  obtain ⟨P',qs,_⟩ := am_total w rq s
  have left := ag_distrib w ua Uu Ua (am_compose w qx xt qs)
  exact am_move w xt am_refl am_refl ((am_cancel w nq qs qY).mpr (grp.single left add))

/-- Vanishing for the whole doubled interval with a visible join is
    equivalent to zero trace. The two implications use the same word. -/
theorem joined_mode_iff (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (dd : am_mul Q e o d d z) (path : WeakString Q e o K L i d q T)
    (col : Columns Q e o (Gaussian Q e o i) K L z q u h v g)
    (rep : RepresentsForm Q e o q u h v g T) :
    JoinedMode Q e o T ↔ Diagonal Q u v g o := by
  obtain ⟨hq,nq⟩ := string_mark w hi path
  have rq := gaussian_axis w hq
  have rz := am_closed w dd (ad_axis w dd)
  have rv := (weak_columns_area w hi k' l' col).2.2.1
  constructor
  · rintro ⟨x,y,F,G,rx,ry,nx,yo,first,second,closed⟩
    have left := string_regular w k' l' dd path (am_null w) rx first
    have right := string_regular w k' l' dd path rx ry second
    obtain ⟨a,l,ra,rl,read⟩ := (regular_glue w left right).2.2 closed
    obtain ⟨j,rj,r1,r2⟩ := boundary_split w left right ra rl read
    obtain ⟨U,qx,_⟩ := am_total w rq x
    obtain ⟨Y,qy,_⟩ := am_total w rq y
    obtain ⟨t,diag⟩ := diagonal_total w u v g
    have xt := weak_double_position w nq rep rv diag ra rx rj ry rl first second r1 r2 qx qy
    have to' := ((am_zero w xt).mp ((am_zero w qy).mpr (.inr yo))).resolve_left nx
    obtain ⟨d,dg,td⟩ := diag
    exact ⟨d,dg,(ag_rows w to' am_refl am_refl).mp td⟩
  intro diag
  have nv := weak_midpoint_live w hi k' l' rz col diag
  obtain ⟨x,j,F,rx,rj,first,r1⟩ := string_realize w hi k' l' dd path (am_null w) am_unit
  obtain ⟨y,l,G,ry,rl,second,r2⟩ := string_realize w hi k' l' dd path rx rj
  obtain ⟨U,qx,_⟩ := am_total w rq x
  obtain ⟨H,qj,_⟩ := am_total w rq j
  obtain ⟨Y,qy,_⟩ := am_total w rq y
  have ev := (weak_second w rep am_unit rx rj first r1 qx qj).1
  have nx := fun xo : SameRow Q x o =>
    nv (am_trans (am_congr w am_one_left ev am_refl am_refl) ((am_zero w qx).mpr (.inr xo)))
  have xo := weak_double_position w nq rep rv diag am_unit rx rj ry rl first second r1 r2 qx qy
  have yo := ((am_zero w qy).mp ((am_zero w xo).mpr (.inr am_refl))).resolve_left nq
  exact ⟨x,y,F,G,rx,ry,nx,yo,first,second,boundary_stationary w (boundary_glue w r1 r2)⟩

#print axioms weak_second
#print axioms weak_double_position
#print axioms joined_mode_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
