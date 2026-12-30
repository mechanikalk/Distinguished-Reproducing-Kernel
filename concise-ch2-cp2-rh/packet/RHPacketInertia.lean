import RHRowPacket
import RHChartDomain

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool} {A B C U V W : X × X}
variable {ι : Type} {α β : ι} {I : ι → Prop}
variable {H : (ι → X → Prop) → X → Prop} {Y : ι → X × X}

/-- The internal noncompact form is |a|² − ⟨x,x⟩, the negative
    of the manuscript convention. Its positive directions are interior.
    Orthogonal to one interior vector, a nonnegative vector must vanish. -/
theorem packet_exclusion (w : rw_marked Q e o f M D P)
    (xx : hs_pair Q e o false a x a x i) (pos : ro_positive Q e o i)
    (yx : hs_pair Q e o false b y a x o)
    (yy : hs_pair Q e o false b y b y j) (nonneg : ro_real_square Q e o j) :
    SameRow Q b o ∧ SameRow Q y o := by
  rcases ro_cases w b with bo|nb
  · obtain ⟨_,_,_,_,_,bc,y2,neg,total⟩ := yy
    have eq := (rc_add_zero w ((am_zero w bc).mpr (.inl bo))).mp (an_swap w total)
    have opposed := (ag_rows w am_refl eq am_refl).mp neg
    exact ⟨bo,(ah_anisotropic w y2).mp (ro_proper w (ro_diag w y2) nonneg opposed).1⟩
  -- Cancel the leading coordinate of X + mY. Its diagonal would
  -- still be positive, which is impossible on the plane at infinity.
  obtain ⟨c,ac,_⟩ := (an_group w).inverse a
  obtain ⟨m,mb⟩ := ap_divide w (hs_args w yy).1 (az_diff_axis w (hs_args w xx).1 (am_null w) ac) nb
  have rm := ad_axis w mb
  obtain ⟨v,my,_⟩ := am_total w rm y
  obtain ⟨n,hn⟩ := scalar_norm w rm
  obtain ⟨t,nj,_⟩ := am_total w (norm_pair_axis w hn).1 j
  have nt := ro_product w (ro_diag w (norm_pair_axis w hn)) nonneg nj
  obtain ⟨r,mr,mn⟩ := hn
  have vv := hs_norm w yy mr mb my mn nj
  have vx := hs_first w yx mb my (am_zero_right w rm)
  have sum := (an_group w).reversible.toProbeSum
  have zero := sum.zero (ra_origin w)
  obtain ⟨z,xv⟩ := sum.total x v
  obtain ⟨d,it⟩ := sum.total i t
  have zx := hs_add w xx vx ac xv (zero i).2
  have zv := hs_add w (hs_swap w vx am_star_zero) vv ac xv (zero t).1
  have zz := hs_add w (hs_swap w zx (hs_adjoint w xx xx))
    (hs_swap w zv (hs_adjoint w vv vv)) ac xv it
  exact (ball_lift_live w zz (ro_rise w nt pos (an_swap w it)) am_refl).elim

/-- The whole orthogonal complement is definite in the other sign.
    This uses the order recovered on the scalar axis. -/
theorem packet_orthogonal (w : rw_marked Q e o f M D P)
    (xx : hs_form Q e o false A A i) (pos : ro_positive Q e o i)
    (yx : hs_form Q e o false B A o) (yy : hs_form Q e o false B B j) :
    (SameRow Q B.1 o ∧ SameRow Q B.2 o) ∨
    ∃ t, ro_positive Q e o t ∧ IntrinsicSum Q j t o := by
  rcases ro_trichotomy w (hs_adjoint w yy yy) with blank|positive|negative
  · exact .inl (packet_exclusion w xx pos yx yy (ro_transport w ro_zero (am_rev blank)))
  · exact .inl (packet_exclusion w xx pos yx yy positive.1)
  exact .inr negative

/-- No subspace containing an interior lift has a nonzero radical.
    In fact only membership of the interior lift and the tested vector
    is needed. There is no dimension, rank or independence hypothesis. -/
theorem packet_nondegenerate (w : rw_marked Q e o f M D P)
    (xx : hs_form Q e o false A A i) (pos : ro_positive Q e o i)
    (S : X × X → Prop) (inside : S A) (member : S B)
    (radical : ∀ C, S C → hs_form Q e o false B C o) :
    SameRow Q B.1 o ∧ SameRow Q B.2 o :=
  packet_exclusion w xx pos (radical A inside) (radical B member) ro_zero

/-- The maximum number of pairwise orthogonal interior directions
    in a nonempty interior packet span is exactly one. -/
theorem packet_index (w : rw_marked Q e o f M D P)
    (S : X × X → Prop) (inside : S A)
    (xx : hs_form Q e o false A A i) (pos : ro_positive Q e o i) :
    (∃ B j, S B ∧ hs_form Q e o false B B j ∧ ro_positive Q e o j) ∧
    (∀ B C j k, S B → S C → hs_form Q e o false B B j → ro_positive Q e o j →
      hs_form Q e o false C C k → ro_positive Q e o k → ¬ hs_form Q e o false C B o) := by
  refine ⟨⟨A,i,inside,xx,pos⟩,?_⟩
  intro B C j k _ _ bb pj cc pk cb
  exact ball_lift_live w cc pk (packet_exclusion w bb pj cb cc pk.1).1

#print axioms packet_exclusion
#print axioms packet_orthogonal
#print axioms packet_nondegenerate
#print axioms packet_index
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
