import RHChartLift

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
variable {sign : Bool} {A B C E F G U V W Z N : X × X}
variable {R S : (X × X) → (X × X) → Prop}


/-- Reflect in the line of N. With ⟨N,N⟩ = d+d the two equations
    are A+U = l N and l d = ⟨A,N⟩. -/
def LineReflection (Q : X → X → Prop) (e o : X) (sign : Bool) (N : X × X)
    (d : X) (A U : X × X) :=
  ∃ l a W, hs_form Q e o sign A N a ∧ am_mul Q e o l d a ∧ hs_smul Q e o l N W ∧
    IntrinsicSum Q A.1 U.1 W.1 ∧ IntrinsicSum Q A.2 U.2 W.2

theorem reflect_total (w : rw_marked Q e o f M D P)
    (nn : hs_form Q e o sign N N n) (rd : Aligned Q e d) (nd : ¬ SameRow Q d o) :
    hs_defined Q e (LineReflection Q e o sign N d) := by
  intro A ra
  obtain ⟨a,an'⟩ := hs_total w sign ra (hs_args w nn).1 A.2 N.2
  obtain ⟨l,ld⟩ := ap_divide w rd (hs_axis w an') nd
  obtain ⟨i,li,_⟩ := am_total w (ad_axis w ld) N.1
  obtain ⟨j,lj,_⟩ := am_total w (ad_axis w ld) N.2
  obtain ⟨u,au⟩ := (an_group w).reversible.onto A.1 i
  obtain ⟨v,av⟩ := (an_group w).reversible.onto A.2 j
  exact ⟨(u,v),l,a,(i,j),an',ld,⟨li,lj⟩,au,av⟩

/-- The reflected point gives the same reading on the reflection axis. -/
theorem reflect_symm (w : rw_marked Q e o f M D P)
    (nn : hs_form Q e o sign N N n) (dd : IntrinsicSum Q d d n)
    (au : LineReflection Q e o sign N d A U) : LineReflection Q e o sign N d U A := by
  obtain ⟨l,a,W,an',ld,ln,px,py⟩ := au
  obtain ⟨b,lb,_⟩ := am_total w (ad_axis w ld) n
  have wn := hs_first w nn ln.1 ln.2 lb
  have un := hs_minus_left w wn an' px py (ag_distrib w dd ld ld lb)
  exact ⟨l,a,W,un,ld,ln,an_swap w px,an_swap w py⟩

/-- The two terms ⟨A+U,B⟩ and ⟨A,B+V⟩ agree since the half norm
    is self-adjoint. Subtract ⟨A,B⟩ on both sides. -/
theorem reflect_adjoint (w : rw_marked Q e o f M D P)
    (fixed : am_star Q e o d d)
    (au : LineReflection Q e o sign N d A U) (bv : LineReflection Q e o sign N d B V)
    (av : hs_form Q e o sign A V r) : hs_form Q e o sign U B r := by
  obtain ⟨l,a,W,an',ld,ln,px,py⟩ := au
  obtain ⟨m,b,Z,bn,md,mn,qx,qy⟩ := bv
  obtain ⟨k,rk,mk,_⟩ := am_star_total w (ad_axis w md)
  obtain ⟨s,kd,_⟩ := am_total w rk d
  have nb := hs_swap w bn (ac_star_product w mk fixed md kd)
  obtain ⟨p,ls,_⟩ := am_total w (ad_axis w ld) s
  obtain ⟨q,ka,_⟩ := am_total w rk a
  have pq := az_actions w (ap_star_add w) kd ls ld ka
  have wb := hs_first w nb ln.1 ln.2 ls
  have az := hs_second w an' mk mn.1 mn.2 ka
  obtain ⟨c,ab⟩ := hs_total w sign (hs_args w an').1 (hs_args w bn).1 A.2 B.2
  obtain ⟨t,cr⟩ := (an_group w).reversible.toProbeSum.total c r
  have tq := hs_unique w (hs_add_right w (T:=A) (U:=B) (V:=V) (W:=Z) ab av qx qy cr) az
  exact hs_minus_left w wb ab px py ((ag_rows w am_refl am_refl (am_trans tq (am_rev pq))).mp cr)

theorem reflect_preserves (w : rw_marked Q e o f M D P)
    (nn : hs_form Q e o sign N N n) (dd : IntrinsicSum Q d d n)
    (fixed : am_star Q e o d d) : hs_preserves Q e o sign (LineReflection Q e o sign N d) := by
  intro A B U V au bv r
  exact ⟨reflect_adjoint w fixed au (reflect_symm w nn dd bv),
    reflect_adjoint w fixed (reflect_symm w nn dd au) bv⟩

#print axioms LineReflection
#print axioms reflect_total
#print axioms reflect_symm
#print axioms reflect_adjoint
#print axioms reflect_preserves
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
