import RHQuotientLift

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
variable {A B C E F G H I J N S T U V W Y Z : X × X × X}

variable {ν : (X × X × X) → (X × X × X) → (X × X × X) → X → Prop}
variable {A' B' C' E' F' G' : X × X × X} {a' b' c' d' i' j' k' l' : X}

/-- U is a lift of the pencil member given by the polar of A.
    This definition compares incidences against all probes. -/
def PencilMember (Q : X → X → Prop) (e o f : X) (sign : Bool)
    (E A : X × X × X) (x : X) (U : X × X × X) : Prop :=
  hp_axes Q e U ∧ ∀ Y z, hp_coords Q e o f Y z →
    (hp_det Q e o E U Y o ↔ hs_pair Q e o sign Y.1 z A.1 x o)

/-- For R(A) the signed pole of E,A, det(E,Y,R(A)) = h(E,E) h(Y,A).
    The mixed term vanishes for every Y, including probes outside E-perp. -/
theorem complement_eval (w : rw_marked Q e o f M D P)
    (pol : hp_polar Q e o f sign E p A x U u)
    (pp : hs_pair Q e o sign E.1 p E.1 p d) (pa : hs_pair Q e o sign E.1 p A.1 x o)
    (yz : hp_coords Q e o f Y z) (ya : hs_pair Q e o sign Y.1 z A.1 x i)
    (di : am_mul Q e o d i r) : hp_det Q e o E Y U r := by
  obtain ⟨_,_,left⟩ := hp_polar_total w sign pol.1 yz
  obtain ⟨_,yp⟩ := hs_total w sign yz.1.1 pol.1.1.1 z p
  exact (pole_eval_iff w left pol.2.2.1).mpr ((hp_lagrange_minor w left pol pp pa yp ya).mp
    ⟨r,o,di,am_zero_left,((an_group w).reversible.toProbeSum.zero (ra_origin w) r).1⟩)

/-- A nonzero point may have zero self-pairing on the negative face.
    Use a pivot against the whole space instead of dividing by its diagonal. -/
theorem complement_live (w : rw_marked Q e o f M D P)
    (pol : hp_polar Q e o f sign E p A x U u)
    (pp : hs_pair Q e o sign E.1 p E.1 p d) (nd : ¬ SameRow Q d o)
    (pa : hs_pair Q e o sign E.1 p A.1 x o) (na : ¬ hp_same Q A (o,o,o)) :
    ¬ hp_same Q U (o,o,o) := by
  rcases polar_pivot w sign pol.2.1.1.1 x with zero|⟨c,z,i,ya,ni⟩
  · exact False.elim (na ((hp_compact_null w pol.2.1).mp ((hs_anisotropic w).mpr zero)))
  obtain ⟨_,_,yz⟩ := hp_resolve w (hs_args w ya).1 z
  obtain ⟨_,di,_⟩ := am_total w (hs_axis w pp) i
  have vol := complement_eval w pol pp pa yz ya di
  intro dead
  have zero : hp_smul Q e o o U U :=
    ⟨am_move w am_zero_left am_refl am_refl (am_rev dead.1),
     am_move w am_zero_left am_refl am_refl (am_rev dead.2.1),
     am_move w am_zero_left am_refl am_refl (am_rev dead.2.2)⟩
  exact aq_live w di nd ni (hp_det_unique w vol ((det_volume w).2.2.2.2.1 vol zero am_zero_left))

theorem complement_member (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (pol : hp_polar Q e o f sign E p A x U u)
    (pp : hs_pair Q e o sign E.1 p E.1 p d) (nd : ¬ SameRow Q d o)
    (pa : hs_pair Q e o sign E.1 p A.1 x o) : PencilMember Q e o f sign E A x U := by
  refine ⟨pol.2.2.1.1,?_⟩
  intro Y z yz
  have flip {r s : X} (lhs : hp_det Q e o E U Y r) (rhs : hp_det Q e o E Y U s) :
      IntrinsicSum Q r s o :=
    volume_exchange w (det_volume w) yz.1 pol.1.1 pol.2.2.1.1
      (hp_rotate_det w (hp_rotate_det w lhs)) (hp_rotate_det w (hp_rotate_det w rhs))
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  constructor
  · intro h
    obtain ⟨i,ya⟩ := hs_total w sign yz.1.1 pol.2.1.1.1 z x
    obtain ⟨_,di,_⟩ := am_total w (hs_axis w pp) i
    have eq := an_unique w (flip h (complement_eval w pol pp pa yz ya di)) (zero o).1
    exact (hs_zero w ya).mp (((am_zero w di).mp eq).resolve_left nd)
  intro h
  obtain ⟨r,vol⟩ := hp_det_total w pol.1.1 pol.2.2.1.1 yz.1
  have eq : r = o := pin (rw_exact pin (am_null w))
    (an_unique w (an_swap w (flip vol (complement_eval w pol pp pa yz h
      (am_zero_right w (hs_axis w pp))))) (zero o).1)
  subst r
  exact vol

theorem member_join (w : rw_marked Q e o f M D P)
    (one : PencilMember Q e o f sign E A x U) (two : PencilMember Q e o f sign E A x V) :
    SameJoin Q e o E U E V := by
  intro Y
  have same (hy : hp_axes Q e Y) : hp_det Q e o E U Y o ↔ hp_det Q e o E V Y o := by
    obtain ⟨z,yz⟩ := hp_coords_total w hy
    exact (one.2 Y z yz).trans (two.2 Y z yz).symm
  exact ⟨fun h => (same h.2.2.1).mp h,fun h => (same h.2.2.1).mpr h⟩

/-- One multiplier for all four brackets, linear first slot. -/
theorem complement_bracket (w : rw_marked Q e o f M D P)
    (left : hp_polar Q e o f sign E p A x U u) (right : hp_polar Q e o f sign E p B y V v)
    (pp : hs_pair Q e o sign E.1 p E.1 p d) (pb : hs_pair Q e o sign E.1 p B.1 y o)
    (vol : hp_det Q e o E A B i) (ij : am_star Q e o i j) (dj : am_mul Q e o d j r) :
    hp_det Q e o E U V r :=
  complement_eval w right pp pb left.2.2.1
    (hs_swap w ((pole_eval_iff w left right.2.1).mp vol) ij) dj

#print axioms PencilMember
#print axioms complement_eval
#print axioms complement_live
#print axioms complement_member
#print axioms member_join
#print axioms complement_bracket
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
