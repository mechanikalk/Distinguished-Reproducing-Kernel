import HWReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f z n u h x j v g y k : X}

/-- With the same norm at each step, the two column identities
    propagate to the next pair of columns. -/
theorem hx_turn (w : rw_marked Q e o f M D P)
    (one : NormStep Q e o z n u h x j) (two : NormStep Q e o z n v g y k)
    (hu : am_mul Q e o z v h) (uv : IntrinsicSum Q u v y) :
    am_mul Q e o z y j ∧ ∀ b c, NormStep Q e o z n y k b c → IntrinsicSum Q x y b := by
  obtain ⟨_,_,zu,ha,nu,bj⟩ := one
  obtain ⟨_,_,_,_,nv,dk⟩ := two
  obtain ⟨_,zy,_⟩ := am_total w (ad_axis w hu) y
  have zj := am_move w zy am_refl am_refl
    ((an_group w).single (ag_distrib w (an_swap w uv) hu zu zy) ha)
  refine ⟨zj,?_⟩
  rintro b c ⟨_,_,za,ka,ny,tc⟩
  have jk := an_swap w ((ag_rows w am_refl (am_congr w za zj am_refl am_refl) am_refl).mp ka)
  exact raq_medial w (ag_distrib w uv nu nv ny) jk bj dk tc

/-- The second initial column advances to a unit position. -/
theorem hx_second (w : rw_marked Q e o f M D P) (rz : Aligned Q e z) (rn : Aligned Q e n) :
    ∀ b c, NormStep Q e o z n o e b c → IntrinsicSum Q e o b := by
  rintro b c ⟨_,_,zo,ea,no,dc⟩
  have ec := (rc_add_zero w (am_congr w zo (am_zero_right w rz) am_refl am_refl)).mp ea
  have zero := am_congr w no (am_zero_right w rn) am_refl am_refl
  exact (ag_rows w (am_rev ec) zero am_refl).mp (an_swap w dc)

#print axioms hx_turn
#print axioms hx_second
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
