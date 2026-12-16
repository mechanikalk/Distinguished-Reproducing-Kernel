import SignedFocusMotion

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

theorem hs_focus_identify (s : hs_focus Q e o)
    (all : ∀ z, hs_col Q x y z) : SameRow Q x y := by
  have xy : Aligned Q x y := by
    rcases hs_col_read.mp (all o) with ⟨h,_⟩|⟨t,_,_,ot⟩
    · exact h
    exact (s.2.1 t ot).elim
  rcases hs_focus_status s x with zx|nx
  · rcases hs_focus_status s y with zy|ny
    · exact hs_shift_blank zx zy
    obtain ⟨a,off⟩ := hs_focus_outside s ny
    exact (off ((hs_col_pivot zx).mp (all a))).elim
  obtain ⟨a,off⟩ := hs_focus_outside s nx
  rcases hs_col_read.mp (all a) with ⟨_,xa,_⟩|⟨t,xt,yt,_⟩
  · exact (off xa).elim
  exact ge_touch xy xt yt

theorem hs_focus_rows (s : hs_focus Q e o) :
    SameRow Q x y ↔ ∀ z, hs_col Q x y z := by
  refine ⟨?_,hs_focus_identify s⟩
  intro row z
  have xx : SameRow Q x x := fun _ => Iff.rfl
  have zz : SameRow Q z z := fun _ => Iff.rfl
  exact ((hs_focus_twins s).2.2 xx row zz).mp (hs_focus_fan s x z)

theorem hs_focus_transport (s : hs_focus Q e o)
    (g : hs_col_action Q G) (xa : G x a) (yb : G y b) :
    SameRow Q x y ↔ SameRow Q a b := by
  constructor
  · intro row
    apply hs_focus_identify s
    intro c
    obtain ⟨z,zc⟩ := g.2.1 c
    exact (g.2.2 xa yb zc).mp ((hs_focus_rows s).mp row z)
  intro row
  apply hs_focus_identify s
  intro z
  obtain ⟨c,zc⟩ := g.1 z
  exact (g.2.2 xa yb zc).mpr ((hs_focus_rows s).mp row c)

theorem hs_focus_pencil (s : hs_focus Q e o)
    (diff : ¬ SameRow Q x y)
    (a1 : hs_col Q x y a) (b1 : hs_col Q x y b) : hs_col Q x a b := by
  obtain ⟨_,g,ox⟩ := hs_focus_hom s x
  obtain ⟨u,uy⟩ := g.2.1 y
  obtain ⟨v,va⟩ := g.2.1 a
  obtain ⟨w,wb⟩ := g.2.1 b
  have nu : ¬ Origin Q u := fun h =>
    diff ((hs_focus_transport s g ox uy).mp (hs_shift_blank s.2.1 h))
  have uv := (hs_col_pivot s.2.1).mp ((g.2.2 ox uy va).mpr a1)
  have uw := (hs_col_pivot s.2.1).mp ((g.2.2 ox uy wb).mpr b1)
  exact (g.2.2 ox va wb).mp
    ((hs_col_pivot s.2.1).mpr (hs_focus_join s nu (total_aligned_flip uv) uw))

/-- Deciding blankness suffices to compare arbitrary rows once the
    first point can be transported to the blank. -/
theorem hs_focus_decide (s : hs_focus Q e o) (x y : X) :
    SameRow Q x y ∨ ¬ SameRow Q x y := by
  obtain ⟨_,g,ox⟩ := hs_focus_hom s x
  obtain ⟨b,by'⟩ := g.2.1 y
  have eq := hs_focus_transport s g ox by'
  rcases hs_focus_status s b with z|nb
  · exact .inl (eq.mp (hs_shift_blank s.2.1 z))
  exact .inr (fun row => nb (fun t q => s.2.1 t ((eq.mpr row t).mpr q)))

theorem hs_focus_split (s : hs_focus Q e o) (x y : X) :
    Aligned Q x y ∨ ¬ Aligned Q x y := by
  rcases hs_focus_decide s x y with eq|diff
  · exact .inl (rw_line.mp (.inl eq))
  rcases hs_col_read.mp (hs_focus_fan s x y) with ⟨_,xy,_⟩|⟨t,xt,_,yt⟩
  · exact .inl xy
  exact .inr (fun xy => diff (ge_touch xy xt yt))

#print axioms hs_focus_identify
#print axioms hs_focus_rows
#print axioms hs_focus_transport
#print axioms hs_focus_pencil
#print axioms hs_focus_decide
#print axioms hs_focus_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
