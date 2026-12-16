import SignedColParallel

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

/-- Change coordinates by an arbitrary symmetry of collinearity,
    apply a motion that preserves every direction, and come back.
    The resulting relation preserves each original direction. -/
theorem hs_col_conjugate (s : hs_local_plane Q e o f R)
    (hom : ∀ x, ∃ G, hs_col_action Q G ∧ G o x)
    (g : hs_col_action Q G) (h : Generation.Parallel Q H) :
    Generation.Parallel Q (Chain G (Chain H (Reverse G))) := by
  have act := hs_col_chain g (hs_col_chain (hs_col_flat s h) (hs_col_flip g))
  refine ⟨act.1,act.2.1,?_⟩
  rintro k x y u v nk ⟨a,xa,b,ab,ub⟩ ⟨c,yc,d,cd,vd⟩
  obtain ⟨l,nl,dir⟩ := hs_col_direction s hom g nk
  exact (dir xa yc).trans ((h.compare nl ab cd).trans (dir ub vd).symm)

/-- Pick a live radial pair and conjugate its action about the
    first point. The return to the original coordinates moves a blank. -/
theorem hs_col_move (s : hs_local_plane Q e o f R)
    (hom : ∀ x, ∃ G, hs_col_action Q G ∧ G o x) :
    ∃ N x y, pmx_map Q N ∧ Origin Q x ∧ N x y ∧ ¬ Origin Q y := by
  obtain ⟨a,b,na,nb,al,diff⟩ := hs_col_two s hom
  obtain ⟨G,g,oa⟩ := hom a
  obtain ⟨y,yb⟩ := g.2.1 b
  obtain ⟨H,_,p,ab⟩ := hs_shift_orbit s na nb al
  have m := hs_col_conjugate s hom g (hs_shift_parallel s p)
  exact ⟨_,o,y,pmx_of m,s.2.1,⟨a,oa,b,ab,yb⟩,
    fun z => diff ((hs_col_transport s hom g oa yb).mp (hs_shift_blank s.2.1 z))⟩

theorem hs_col_points (s : hs_local_plane Q e o f R) :
    (∀ x, ∃ G, hs_col_action Q G ∧ G o x) ↔
    (∀ x, ∃ y, hs_shift_point Q e o f x y) := by
  constructor
  · intro hom
    exact (hs_shift_total s).mpr (hs_col_move s hom)
  intro all x
  obtain ⟨m,oe⟩ := hs_shift_generated s all
  obtain ⟨_,p,ox⟩ := hs_shift_all s (pmx_of m.toParallel) oe x
  exact ⟨_,hs_col_flat s p,ox⟩

/-- Moving every row by some exact symmetry has the same strength
    as moving one blank. The clause on the left singles out no row. -/
theorem hs_col_mobile (s : hs_local_plane Q e o f R) :
    (∀ x, ∃ G y, hs_col_action Q G ∧ G x y ∧ ¬ SameRow Q x y) ↔
    (∀ x, ∃ G, hs_col_action Q G ∧ G o x) := by
  constructor
  · intro move
    obtain ⟨_,y,g,oy,apart⟩ := move o
    exact hs_col_transitive s g s.2.1 oy (fun h => apart (hs_shift_blank s.2.1 h))
  intro hom x
  rcases hs_col_status s x with zx|nx
  · obtain ⟨_,g,oe⟩ := hom e
    exact ⟨_,e,hs_col_chain (hs_col_twins s) g,⟨o,hs_shift_blank zx s.2.1,oe⟩,
      fun row => (hs_shift_marks s).1 (fun t h => zx t ((row t).mpr h))⟩
  obtain ⟨_,g,ox⟩ := hom x
  exact ⟨_,o,hs_col_flip g,ox,fun row => nx (fun t h => s.2.1 t ((row t).mp h))⟩

/-- Either the whole space is transitive, or every exact symmetry
    must preserve blankness. The implication uses no logical case
    split on existence of a solution. -/
theorem hs_col_fixed (s : hs_local_plane Q e o f R)
    (fail : ¬ ∀ x, ∃ G, hs_col_action Q G ∧ G o x) (g : hs_col_action Q G)
    (xy : G x y) : Origin Q x ↔ Origin Q y := by
  constructor
  · intro zx
    exact (hs_col_status s y).resolve_right (fun ny =>
      fail (hs_col_transitive s g zx xy ny))
  intro zy
  exact (hs_col_status s x).resolve_right (fun nx =>
    fail (hs_col_transitive s (hs_col_flip g) zy xy nx))

#print axioms hs_col_conjugate
#print axioms hs_col_move
#print axioms hs_col_points
#print axioms hs_col_mobile
#print axioms hs_col_fixed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
