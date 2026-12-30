import OPFirstRowUnique

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Equality of the mark and the returned row is the exact missing
    condition. The image comparison uses no factorization. -/
theorem op_first_row_whole (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hx : rc_count Q e o x) (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e n)
    (first : OPFirstRow Q e o i x p) : OPColumnReturn Q e i x p ↔ CountCover Q e o n := by
  obtain ⟨A,B,pair,ep,imm,⟨b,hit,ab⟩,_⟩ := first
  have hp : rc_count Q e o p := imm.1 ⟨p,⟨e,count_one w,ep⟩,am_refl⟩
  have hn := rc_succ (count_mul w hx hx xx) ae
  have cover := (count_action_cover w pair ep).mpr imm
  have ret := op_column_return w hi hx xx ae
  have pn := cd_move w ((count_image_action w pair ep b).mp ab) am_refl
    (am_rev ((ret b).mp hit))
  have sub := (count_image_order w hn).mp pn
  constructor
  · intro eq
    have np := (count_image_order w hp).mp (cd_move w (cd_self w hn) am_refl ((ret p).mp eq))
    refine ⟨count_image_inside w hn,fun full => cover.2.1 (fun {_} h => sub (full h)),?_⟩
    intro c hc gap
    rcases cover.2.2 c hc (fun {_} h => gap (np h)) with back|full
    · exact .inl (fun {_} h => np (back h))
    exact .inr full
  intro immediate
  rcases immediate.2.2 p hp sub with back|full
  · exact (ret p).mpr (cd_antisymm w ((count_image_order w hp).mpr back) pn)
  exact (cover.2.1 full).elim

/-- Read the very same equality by the two original faces. -/
theorem op_first_row_faces (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o) (even : CountEven Q e o x)
    (xi : IntrinsicSum Q x i z) (zt : am_star Q e o z t) (first : OPFirstRow Q e o i x p) :
    OPColumnReturn Q e i x p ↔ OPTwoFaces Q e o i z t := by
  obtain ⟨k,hk,kk⟩ := even
  obtain ⟨d,two⟩ := (an_group w).reversible.toProbeSum.total e e
  obtain ⟨a,_,xx⟩ := cd_mul w hx hx
  obtain ⟨n,ae⟩ := (an_group w).reversible.toProbeSum.total a e
  exact (op_first_row_whole w hi hx xx ae first).trans
    (op_face_only w hi two hx nx xx ae ⟨k,hk,(ri_double w two).mpr kk⟩ xi zt).2

#print axioms op_first_row_whole
#print axioms op_first_row_faces
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
