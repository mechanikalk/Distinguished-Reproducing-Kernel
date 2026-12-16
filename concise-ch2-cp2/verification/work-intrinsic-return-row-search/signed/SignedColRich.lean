import SignedColRows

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

/-- Intersect the two chosen directions. The axial contact on
    their common column is a third row different from both. -/
theorem hs_col_triangle (s : hs_local_plane Q e o f R)
    (hom : ∀ x, ∃ G, hs_col_action Q G ∧ G o x) :
    ∃ u, hs_col Q e f u ∧ ¬ SameRow Q e f ∧ ¬ SameRow Q e u ∧ ¬ SameRow Q f u := by
  obtain ⟨t,et,ft⟩ := hs_col_meet s hom s.2.2.2.2.1
  obtain ⟨u,tu,hit⟩ := hs_col_axis s (x := t) (fun h => h _ (s.1 _ _ et))
  have ut := s.1 _ _ hit
  have nu : ¬ Origin Q u := fun h => h t ut
  have ef := (hs_shift_marks s).2.2.1
  have fe := (hs_shift_marks s).2.2.2
  refine ⟨u,.inr ⟨t,et,ft,ut⟩,fun row => s.2.2.2.2.1 (rw_line.mp (.inl row)),?_,?_⟩
  · intro row
    have along := hs_col_join s nu (rw_line.mp (.inl row)) (total_aligned_flip tu)
    obtain ⟨v,r,fv⟩ := rw_hit s.1 (rw_line.mpr along) ft
    exact ef v r fv
  intro row
  have along := hs_col_join s nu (rw_line.mp (.inl row)) (total_aligned_flip tu)
  obtain ⟨v,r,ev⟩ := rw_hit s.1 (rw_line.mpr along) et
  exact fe v r ev

/-- Bring the first point of this triple to the blank. The other
    two give distinct live rows on a single radial line. -/
theorem hs_col_two (s : hs_local_plane Q e o f R)
    (hom : ∀ x, ∃ G, hs_col_action Q G ∧ G o x) :
    ∃ x y, ¬ Origin Q x ∧ ¬ Origin Q y ∧ Aligned Q x y ∧ ¬ SameRow Q x y := by
  obtain ⟨u,tri,ef,eu,fu⟩ := hs_col_triangle s hom
  obtain ⟨_,g,oe⟩ := hom e
  obtain ⟨x,xf⟩ := g.2.1 f
  obtain ⟨y,yu⟩ := g.2.1 u
  exact ⟨x,y,fun h => ef ((hs_col_transport s hom g oe xf).mp (hs_shift_blank s.2.1 h)),
    fun h => eu ((hs_col_transport s hom g oe yu).mp (hs_shift_blank s.2.1 h)),
    (hs_col_pivot s.2.1).mp ((g.2.2 oe xf yu).mpr tri),
    fun h => fu ((hs_col_transport s hom g xf yu).mp h)⟩

/-- Transport a second live representative on a line first to
    the chosen axis and then to an arbitrary direction. -/
theorem hs_col_reach (s : hs_local_plane Q e o f R)
    (hom : ∀ x, ∃ G, hs_col_action Q G ∧ G o x)
    (nx : ¬ Origin Q x) (ny : ¬ Origin Q y) (al : Aligned Q x y)
    (diff : ¬ SameRow Q x y) :
    ∃ v, ¬ Origin Q v ∧ Aligned Q e v ∧ ¬ SameRow Q e v := by
  obtain ⟨_,_,_,a,d,xa,h,ea⟩ := hs_col_path s nx
  obtain ⟨b,yb⟩ := d.left y
  obtain ⟨v,vb⟩ := h.1.2.1 b
  have nb : ¬ Origin Q b := fun z => ny ((d.origin yb).mpr z)
  have ab := (ir_aligned d xa yb).mp al
  have eb := total_aligned_flip ((h.1.2.2 ea b).mpr (total_aligned_flip ab))
  refine ⟨v,fun z => nb ((sc_origin h vb).mp z),(h.1.2.2 vb e).mpr eb,?_⟩
  intro row
  have same := pmx_row s.1 (pmx_of (hs_shift_parallel s h)) ea vb row
  exact diff ((hs_col_transport s hom (hs_col_bridge s d) xa yb).mpr same)

theorem hs_col_rich (s : hs_local_plane Q e o f R)
    (hom : ∀ x, ∃ G, hs_col_action Q G ∧ G o x) (nk : ¬ Origin Q k) :
    ∃ u, ¬ Origin Q u ∧ Aligned Q k u ∧ ¬ SameRow Q k u := by
  obtain ⟨x,y,nx,ny,al,diff⟩ := hs_col_two s hom
  obtain ⟨v,nv,ev,apart⟩ := hs_col_reach s hom nx ny al diff
  obtain ⟨_,_,_,a,d,ka,h,ea⟩ := hs_col_path s nk
  obtain ⟨b,vb⟩ := h.1.1 v
  obtain ⟨u,ub⟩ := d.right b
  have nb : ¬ Origin Q b := fun z => nv ((sc_origin h vb).mpr z)
  have eb := (h.1.2.2 vb e).mp ev
  have ab := total_aligned_flip ((h.1.2.2 ea b).mp (total_aligned_flip eb))
  refine ⟨u,fun z => nb ((d.origin ub).mp z),(ir_aligned d ka ub).mpr ab,?_⟩
  intro row
  have same := (hs_col_transport s hom (hs_col_bridge s d) ka ub).mp row
  exact apart (pmx_row s.1 (pmx_of (parallel_reverse (hs_shift_parallel s h))) ea vb same)

#print axioms hs_col_triangle
#print axioms hs_col_two
#print axioms hs_col_reach
#print axioms hs_col_rich
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
