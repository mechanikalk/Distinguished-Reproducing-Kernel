import SignedShiftCorner

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

theorem hs_shift_axial (s : hs_local_plane Q e o f R) :
    ∃ t, Radial Q e t ∧ Q e t := by
  obtain ⟨u,r,fu⟩ := (s.2.2.2.2.2.1 f).resolve_right s.2.2.2.2.1
  obtain ⟨t,et,hit⟩ := hs_ray_bridge s.2.2.1.1 s.2.2.2.1 (rw_align r) fu
  exact rw_hit s.1 (rw_line.mpr et) hit

/-- On the axis, a single transverse reading determines a row. -/
theorem hs_shift_pin (s : hs_local_plane Q e o f R)
    (nk : ¬ Origin Q k) (hit : ∃ t, Radial Q e t ∧ Q k t)
    (ex : Aligned Q e x) (ey : Aligned Q e y) (same : Same Q k x y) :
    SameRow Q x y := by
  rcases hs_shift_test s nk x with ⟨t,rt,xt⟩|quiet
  · obtain ⟨_,_,p,u⟩ := (hs_shift_axis s ex).resolve_left (fun z => z t xt)
    have xy := total_aligned_flip ((p.1.2.2 u y).mp (total_aligned_flip ey))
    exact ge_touch xy xt ((same t rt).mp xt)
  have blank {a : X} (ea : Aligned Q e a) (ka : sx_quiet Q k a) : Origin Q a :=
    hs_shift_detect s hit a (fun t both => both.elim ((hs_shift_line s a).mpr ea t) (ka t))
  exact hs_shift_blank (blank ex quiet) (blank ey (fun t r h => quiet t r ((same t r).mpr h)))

/-- To compare two points on the axis, use an off-axis point
    having the same e reading. One corner at f supplies all of them. -/
theorem hs_shift_anchor (s : hs_local_plane Q e o f R) (fg : hs_shift_corner Q e o f f a)
    (ex : Aligned Q e x) : ∃ u, ¬ Aligned Q e u ∧ Same Q e x u := by
  obtain ⟨ne,_,ef,_⟩ := hs_shift_marks s
  have off := s.2.2.2.2.1
  have low : Same Q e o f := fun t r =>
    ⟨fun h => (s.2.1 t h).elim,fun h => (ef t r h).elim⟩
  rcases hs_shift_axis s ex with z|⟨H,G,h,u⟩
  · exact ⟨f,off,fun t r => (hs_shift_blank z s.2.1 t).trans (low t r)⟩
  obtain ⟨b,ab⟩ := h.1.1 a
  exact ⟨b,fun eb => off ((hs_shift_track s fg.1).mpr ((h.1.2.2 ab e).mpr eb)),
    ((hs_shift_parallel s h).compare ne u ab).mp (fg.2 e ne low)⟩

theorem hs_shift_cases (s : hs_local_plane Q e o f R) (x : X) :
    ¬ Aligned Q e x ∨ Aligned Q e x := by
  rcases s.2.2.2.2.2.1 x with ⟨t,ft,xt⟩|ex
  · exact .inl (fun ex => (hs_shift_line s x).mpr ex t ft xt)
  exact .inr ex

/-- All pairs now obey the forward comparison, even if both
    inputs lie on the axis and neither was tested against the other. -/
theorem hs_shift_forward (s : hs_local_plane Q e o f R)
    (all : ∀ x, ∃ y, hs_shift_point Q e o f x y) (nk : ¬ Origin Q k)
    (xy : hs_shift_point Q e o f x y) (ab : hs_shift_point Q e o f a b)
    (same : Same Q k x a) : Same Q k y b := by
  rcases hs_shift_cases s a with off|ea
  · exact xy.2 a b off ab.1 k nk same
  rcases hs_shift_cases s x with off|ex
  · exact flip (ab.2 x y off xy.1 k nk (flip same))
  have ey := (hs_shift_track s xy.1.1).mp ex
  have eb := (hs_shift_track s ab.1.1).mp ea
  obtain ⟨ne,nf,_⟩ := hs_shift_marks s
  rcases hs_shift_test s ne k with hit|quiet
  · have row := hs_shift_pin s nk hit ex ea same
    obtain ⟨g,fg⟩ := all f
    obtain ⟨u,off,xu⟩ := hs_shift_anchor s fg.1 ex
    obtain ⟨v,uv⟩ := all u
    have au : Same Q e a u := fun t r => (row t).symm.trans (xu t r)
    have yb := link (xy.2 u v off uv.1 e ne xu) (flip (ab.2 u v off uv.1 e ne au))
    exact fun t _ => hs_shift_pin s ne (hs_shift_axial s) ey eb yb t
  obtain ⟨_,_,h,fk⟩ := hs_shift_orbit s nf nk ((hs_shift_dual s k).mp quiet)
  exact rsl_read s.1 h fk (fun t r =>
    ⟨fun yt => ((hs_shift_line s y).mpr ey t r yt).elim,
      fun bt => ((hs_shift_line s b).mpr eb t r bt).elim⟩)

#print axioms hs_shift_axial
#print axioms hs_shift_pin
#print axioms hs_shift_anchor
#print axioms hs_shift_cases
#print axioms hs_shift_forward
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
