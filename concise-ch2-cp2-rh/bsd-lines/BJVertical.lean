import BJRule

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


variable {g h A B C D' E F G H R S T U V W Y Z : X}
variable {J : X → X → Prop}

/-- Test every row as an output. Even the anchor is an output of
    the original line through the two live reference points. -/
def BJReach (Q : X → X → Prop) (e o n c : X) : Prop :=
  ∀ z Z, BJPoint Q e o c z Z →
    ∃ x U y V, BJPoint Q e o c x U ∧ BJPoint Q e o c y V ∧ BJThird Q e o n x U y V z

theorem bj_vertical (w : rw_marked Q e o f M D P)
    (reach : BJReach Q e o n c) (law : BJRule Q e o n c J) : BJVertical Q e o c J := by
  intro x U y V pt other same
  obtain ⟨b,B,d,E,left,right,line⟩ := reach x U pt
  refine (law b B d E x U left right pt line).trans (law b B d E y V left right other ?_).symm
  obtain ⟨m,l,u,add,lx,mm,test⟩ := line
  exact ⟨m,l,u,add,(ag_rows w am_refl same am_refl).mp lx,mm,test⟩

theorem bj_reference (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j) (Wn : IntrinsicSum Q W n o) :
    BJThird Q e o n e q n j W := by
  have grp := an_group w
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  have diff : ¬ SameRow Q e n := fun eq => am_one_live w (grp.cancel two (zero e).2 (am_rev eq))
  exact ⟨e,q,e,en,defect_assoc w en (an_swap w Wn) (zero e).2,am_one_left,.inl ⟨diff,o,
    ⟨q,q,en,am_one_left,(zero q).2⟩,⟨j,j,(ri_double w two).mp nn,am_one_left,(zero j).2⟩⟩⟩

theorem bj_reach (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (curve : BSDCubic Q e o K L i p n c)
    (nn : am_mul Q e o n n j) (qj : am_mul Q e o q j k)
    (Wn : IntrinsicSum Q W n o) (Wpt : BJPoint Q e o c W o)
    (ept : BJPoint Q e o c e q) (npt : BJPoint Q e o c n j)
    (ref : BJThird Q e o n e q n j W) : BJReach Q e o n c := by
  intro x U pt
  have grp := an_group w
  rcases hs_row_cases w x W with same|ne
  · obtain ⟨m,l,u,add,lW,mm,test⟩ := ref
    exact ⟨e,q,n,j,ept,npt,m,l,u,add,(ag_rows w am_refl (am_rev same) am_refl).mp lW,mm,test⟩
  obtain ⟨r,xr⟩ := grp.reversible.toProbeSum.total x n
  have nr := fun eq => ne (grp.cancel (an_swap w xr) (an_swap w Wn) eq)
  obtain ⟨m,z,t,rm,rz,_,third,zt,rt⟩ :=
    bp_anchor w kc lc hi hp pn two en curve nn qj Wn pt.1 pt.2.1 pt.2.2 xr nr
  have nk := aq_live w qj (count_prime_three w two (an_swap w en)).2.1
    (aq_live w nn (ri_two_live w two) (ri_two_live w two))
  have wz : ¬ SameRow Q W z := fun eq => nk ((am_zero w rt).mpr
    (.inr (grp.single zt ((ag_rows w eq am_refl am_refl).mp Wn))))
  obtain ⟨Z,rZ,onLine,onZ⟩ := third.2.2.1
  obtain ⟨_,u,wx,lz,mm⟩ := third.1
  obtain ⟨b,wb⟩ := grp.reversible.toProbeSum.total W z
  exact ⟨W,o,z,Z,Wpt,⟨rz,rZ,onZ⟩,m,b,u,wb,bp_swap w wx lz wb,mm,.inl ⟨wz,o,
    ⟨o,o,Wn,am_zero_right w (zr_axis w rm),(grp.reversible.toProbeSum.zero (ra_origin w) o).2⟩,
    onLine⟩⟩

#print axioms BJReach
#print axioms bj_vertical
#print axioms bj_reference
#print axioms bj_reach
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
