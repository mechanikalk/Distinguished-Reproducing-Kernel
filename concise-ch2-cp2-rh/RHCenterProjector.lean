import RHProjectorAction
import RHDyadProjector
import RHNorm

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

/-- Subtract a scalar multiple of the input after projecting.
    The centering coefficient is a parameter of the graph. -/
def CenteredProjection (Q : X → X → Prop) (e o : X) (sign : Bool) (j : X)
    (Z U V : X × X) :=
  ∃ B C, Projector Q e o sign Z U B ∧ hs_smul Q e o j U C ∧
    IntrinsicSum Q C.1 V.1 B.1 ∧ IntrinsicSum Q C.2 V.2 B.2

def TurnProjection (Q : X → X → Prop) (e o : X) (sign : Bool) (j i : X)
    (Z U V : X × X) :=
  ∃ W, CenteredProjection Q e o sign j Z U W ∧ hs_smul Q e o i W V

theorem centered_axes (w : rw_marked Q e o f M D P)
    (one : CenteredProjection Q e o sign j Z A B) :
    Aligned Q e A.1 ∧ Aligned Q e B.1 := by
  obtain ⟨_,_,⟨_,_,_,zz,_,az,_,iz⟩,ja,cb,_⟩ := one
  have ra := (hs_args w az).1
  exact ⟨ra,az_diff_axis w (am_closed w ja.1 ra)
    (am_closed w iz.1 (hs_args w zz).1) cb⟩

theorem centered_total (w : rw_marked Q e o f M D P)
    (zz : hs_form Q e o sign Z Z d) (nd : ¬ SameRow Q d o) (rj : Aligned Q e j) :
    hs_defined Q e (CenteredProjection Q e o sign j Z) := by
  intro A ra
  obtain ⟨B,p⟩ := projector_total (A:=A) w zz nd ra
  obtain ⟨C,ja⟩ := carrier_scale w rj A
  obtain ⟨u,cu⟩ := (an_group w).reversible.onto C.1 B.1
  obtain ⟨v,cv⟩ := (an_group w).reversible.onto C.2 B.2
  exact ⟨(u,v),B,C,p,ja,cu,cv⟩

theorem centered_single (w : rw_marked Q e o f M D P)
    (one : CenteredProjection Q e o sign j Z A B)
    (two : CenteredProjection Q e o sign j Z A C) :
    SameRow Q B.1 C.1 ∧ SameRow Q B.2 C.2 := by
  obtain ⟨_,_,p,ja,s,t⟩ := one
  obtain ⟨_,_,q,ka,u,v⟩ := two
  obtain ⟨eq,eq'⟩ := projector_single w p q
  have g := an_group w
  exact ⟨g.cancel ((ag_rows w (am_congr w ja.1 ka.1 am_refl am_refl) am_refl am_refl).mp s) u eq,
    g.cancel ((ag_rows w (am_congr w ja.2 ka.2 am_refl am_refl) am_refl am_refl).mp t) v eq'⟩

/-- For real j both subtractions contribute j times the same comparison. -/
theorem centered_pull (w : rw_marked Q e o f M D P) (fixed : am_star Q e o j j)
    (one : CenteredProjection Q e o sign j Z A B)
    (two : CenteredProjection Q e o sign j Z C E)
    (ae : hs_form Q e o sign A E r) : hs_form Q e o sign B C r := by
  have ra := (centered_axes w one).1
  have rc := (centered_axes w two).1
  obtain ⟨U,V,p,ja,vb,vb'⟩ := one
  obtain ⟨F,G,q,jc,ge,ge'⟩ := two
  obtain ⟨x,ac⟩ := hs_total w sign ra rc A.2 C.2
  obtain ⟨y,jx,_⟩ := am_total w (ad_axis w ja.1) x
  obtain ⟨t,yr⟩ := (an_group w).reversible.toProbeSum.total y r
  have af := hs_add_right w (T:=A) (U:=G) (V:=E) (W:=F)
    (hs_second w ac fixed jc.1 jc.2 jx) ae ge ge' yr
  have uc := (projector_adjoint w p q t).mpr af
  exact hs_minus_left w uc (hs_first w ac ja.1 ja.2 jx) vb vb' yr

theorem centered_adjoint (w : rw_marked Q e o f M D P) (fixed : am_star Q e o j j)
    (one : CenteredProjection Q e o sign j Z A B)
    (two : CenteredProjection Q e o sign j Z C E) (r : X) :
    hs_form Q e o sign B C r ↔ hs_form Q e o sign A E r := by
  refine ⟨?_,centered_pull w fixed one two⟩
  intro h
  obtain ⟨_,_,rs,_⟩ := am_star_total w (hs_axis w h)
  exact hs_swap w (centered_pull w fixed two one (hs_swap w h rs)) (am_star_rev w rs)

theorem turned_axes (w : rw_marked Q e o f M D P)
    (one : TurnProjection Q e o sign j i Z A B) :
    Aligned Q e A.1 ∧ Aligned Q e B.1 := by
  obtain ⟨_,p,iu⟩ := one
  obtain ⟨ra,ru⟩ := centered_axes w p
  exact ⟨ra,am_closed w iu.1 ru⟩

theorem turned_total (w : rw_marked Q e o f M D P)
    (zz : hs_form Q e o sign Z Z d) (nd : ¬ SameRow Q d o)
    (rj : Aligned Q e j) (ri : Aligned Q e i) :
    hs_defined Q e (TurnProjection Q e o sign j i Z) := by
  intro A ra
  obtain ⟨U,p⟩ := centered_total w zz nd rj A ra
  obtain ⟨B,iu⟩ := carrier_scale w ri U
  exact ⟨B,U,p,iu⟩

theorem turned_single (w : rw_marked Q e o f M D P)
    (one : TurnProjection Q e o sign j i Z A B)
    (two : TurnProjection Q e o sign j i Z A C) :
    SameRow Q B.1 C.1 ∧ SameRow Q B.2 C.2 := by
  obtain ⟨_,p,iu⟩ := one
  obtain ⟨_,q,iv⟩ := two
  obtain ⟨eq,eq'⟩ := centered_single w p q
  exact ⟨am_congr w iu.1 iv.1 am_refl eq,am_congr w iu.2 iv.2 am_refl eq'⟩

/-- The quarter-turn of the centered operator is skew-adjoint for
    either signed form. No reality or nonvanishing of the inputs is needed. -/
theorem turned_skew (w : rw_marked Q e o f M D P) (fixed : am_star Q e o j j)
    (hi : Turn Q e o i) (one : TurnProjection Q e o sign j i Z A B)
    (two : TurnProjection Q e o sign j i Z C E)
    (bc : hs_form Q e o sign B C a) (ae : hs_form Q e o sign A E b) :
    IntrinsicSum Q a b o := by
  obtain ⟨U,p,iu⟩ := one
  obtain ⟨V,q,iv⟩ := two
  obtain ⟨x,uc⟩ := hs_total w sign (centered_axes w p).2 (centered_axes w q).1 U.2 C.2
  have av := (centered_adjoint w fixed p q x).mp uc
  have ri := turn_axis w hi
  obtain ⟨k,rk,ik,_⟩ := am_star_total w ri
  obtain ⟨_,ix,_⟩ := am_total w ri x
  obtain ⟨_,kx,_⟩ := am_total w rk x
  have ia := am_move w ix am_refl am_refl (hs_unique w (hs_first w uc iu.1 iu.2 ix) bc)
  have kb := am_move w kx am_refl am_refl (hs_unique w (hs_second w av ik iv.1 iv.2 kx) ae)
  exact ad_right w (an_group w) (turn_star w hi ik).1 ia kb am_zero_left

#print axioms CenteredProjection
#print axioms TurnProjection
#print axioms centered_axes
#print axioms centered_total
#print axioms centered_single
#print axioms centered_pull
#print axioms centered_adjoint
#print axioms turned_axes
#print axioms turned_total
#print axioms turned_single
#print axioms turned_skew
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
