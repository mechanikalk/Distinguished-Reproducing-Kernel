import SignedColOrbit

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

theorem hs_col_axis (s : hs_local_plane Q e o f R) (nx : ¬ Origin Q x) :
    ∃ a, Aligned Q x a ∧ Q x a := by
  obtain ⟨_,_,_,a,d,xa,h,ea⟩ := hs_col_path s nx
  obtain ⟨v,r,ev⟩ := hs_shift_axial s
  obtain ⟨t,at',hit⟩ := hs_ray_pair h ea (rw_align r) ev
  exact hs_ray_bridge d.flip xa at' hit

theorem hs_col_perp (s : hs_local_plane Q e o f R) (nx : ¬ Origin Q x) :
    ∃ a, ¬ Origin Q a ∧ sx_quiet Q a x ∧ sx_quiet Q x a ∧ ¬ Aligned Q x a := by
  obtain ⟨a,na,ax⟩ := hs_shift_perp s x
  have xa := hs_shift_empty s nx ax
  refine ⟨a,na,ax,xa,?_⟩
  intro al
  obtain ⟨u,xu,hit⟩ := hs_col_axis s nx
  obtain ⟨t,rt,xt⟩ := rw_hit s.1 (rw_line.mpr xu) hit
  exact hs_col_right s xa na (total_aligned_flip al) t rt xt

/-- Agreement with every third point distinguishes a row. -/
theorem hs_col_identify (s : hs_local_plane Q e o f R)
    (all : ∀ z, hs_col Q x y z) : SameRow Q x y := by
  have xy : Aligned Q x y := by
    rcases hs_col_read.mp (all o) with ⟨h,_⟩|⟨t,_,_,ot⟩
    · exact h
    exact (s.2.1 t ot).elim
  rcases hs_col_status s x with zx|nx
  · rcases hs_col_status s y with zy|ny
    · exact hs_shift_blank zx zy
    obtain ⟨a,_,_,_,off⟩ := hs_col_perp s ny
    exact (off ((hs_col_pivot zx).mp (all a))).elim
  obtain ⟨a,_,_,_,off⟩ := hs_col_perp s nx
  rcases hs_col_read.mp (all a) with ⟨_,xa,_⟩|⟨t,xt,yt,_⟩
  · exact (off xa).elim
  exact ge_touch xy xt yt

theorem hs_col_total (s : hs_local_plane Q e o f R)
    (hom : ∀ x, ∃ G, hs_col_action Q G ∧ G o x) (x y : X) : hs_col Q x x y := by
  obtain ⟨G,g,ox⟩ := hom x
  obtain ⟨u,uy⟩ := g.2.1 y
  exact (g.2.2 ox ox uy).mp ((hs_col_pivot s.2.1).mpr (hs_col_blank s.2.1 u))

theorem hs_col_rows (s : hs_local_plane Q e o f R)
    (hom : ∀ x, ∃ G, hs_col_action Q G ∧ G o x) : SameRow Q x y ↔ ∀ z, hs_col Q x y z := by
  refine ⟨?_,hs_col_identify s⟩
  intro row z
  have xx : SameRow Q x x := fun _ => Iff.rfl
  have zz : SameRow Q z z := fun _ => Iff.rfl
  exact ((hs_col_twins s).2.2 xx row zz).mp (hs_col_total s hom x z)

theorem hs_col_transport (s : hs_local_plane Q e o f R)
    (hom : ∀ x, ∃ G, hs_col_action Q G ∧ G o x) (g : hs_col_action Q G) (xa : G x a) (yb : G y b) :
    SameRow Q x y ↔ SameRow Q a b := by
  constructor
  · intro row
    apply hs_col_identify s
    intro c
    obtain ⟨z,zc⟩ := g.2.1 c
    exact (g.2.2 xa yb zc).mp ((hs_col_rows s hom).mp row z)
  intro row
  apply hs_col_identify s
  intro z
  obtain ⟨c,zc⟩ := g.1 z
  exact (g.2.2 xa yb zc).mpr ((hs_col_rows s hom).mp row c)

/-- Lines through any point have the same intersection rule
    as the radial lines through a blank representative. -/
theorem hs_col_pencil (s : hs_local_plane Q e o f R)
    (hom : ∀ x, ∃ G, hs_col_action Q G ∧ G o x) (diff : ¬ SameRow Q x y)
    (a1 : hs_col Q x y a) (b1 : hs_col Q x y b) : hs_col Q x a b := by
  obtain ⟨_,g,ox⟩ := hom x
  obtain ⟨u,uy⟩ := g.2.1 y
  obtain ⟨v,va⟩ := g.2.1 a
  obtain ⟨w,wb⟩ := g.2.1 b
  have nu : ¬ Origin Q u := fun h =>
    diff ((hs_col_transport s hom g ox uy).mp (hs_shift_blank s.2.1 h))
  have uv := (hs_col_pivot s.2.1).mp ((g.2.2 ox uy va).mpr a1)
  have uw := (hs_col_pivot s.2.1).mp ((g.2.2 ox uy wb).mpr b1)
  exact (g.2.2 ox va wb).mp
    ((hs_col_pivot s.2.1).mpr (hs_col_join s nu (total_aligned_flip uv) uw))

theorem hs_col_meet (s : hs_local_plane Q e o f R)
    (hom : ∀ x, ∃ G, hs_col_action Q G ∧ G o x) (off : ¬ Aligned Q x y) : ∃ t, Q x t ∧ Q y t := by
  rcases hs_col_read.mp (hs_col_total s hom x y) with ⟨_,xy,_⟩|⟨t,xt,_,yt⟩
  · exact (off xy).elim
  exact ⟨t,xt,yt⟩

#print axioms hs_col_axis
#print axioms hs_col_perp
#print axioms hs_col_identify
#print axioms hs_col_total
#print axioms hs_col_rows
#print axioms hs_col_transport
#print axioms hs_col_pencil
#print axioms hs_col_meet
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
