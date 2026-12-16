import SignedFocusRich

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

/-- Any line missing the new center becomes a contact column.
    All choices of representatives under the moving relation give
    exactly the same test. -/
theorem hs_focus_pull (s : hs_focus Q e o)
    (g : hs_col_action Q G) (ov : G o v) (miss : ¬ hs_col Q x y v) :
    ∃ p, ¬ Origin Q p ∧ ∀ {i j}, G i j → (Q i p ↔ hs_col Q x y j) := by
  obtain ⟨a,ax⟩ := g.2.1 x
  obtain ⟨b,by'⟩ := g.2.1 y
  have diff : ¬ SameRow Q a b := fun eq =>
    miss ((g.2.2 ax by' ov).mp ((hs_focus_rows s).mp eq o))
  have off : ¬ Aligned Q a b := fun ab => miss ((g.2.2 ax by' ov).mp
    (hs_col_read.mpr (.inl ⟨ab,total_aligned_flip (hs_col_blank s.2.1 a),
      total_aligned_flip (hs_col_blank s.2.1 b)⟩)))
  obtain ⟨p,ap,bp⟩ := hs_focus_meet s off
  exact ⟨p,fun z => z a (s.1 _ _ ap),fun ij =>
    (hs_focus_line s diff ap bp).symm.trans (g.2.2 ax by' ij)⟩

theorem hs_focus_column (s : hs_focus Q e o) (axial : ∃ x y, Aligned Q x y ∧ Q x y)
    (g : hs_col_action Q G) (ov : G o v) (nk : ¬ Origin Q k) (miss : ¬ Q v k) :
    ∃ p, ¬ Origin Q p ∧ ∀ {i j}, G i j → (Q i p ↔ Q j k) := by
  obtain ⟨x,y,xk,yk,diff⟩ := hs_focus_wide s axial nk
  obtain ⟨p,np,read⟩ := hs_focus_pull (x := x) (y := y) s g ov
    (fun h => miss ((hs_focus_line s diff xk yk).mp h))
  exact ⟨p,np,fun ij => (read ij).trans (hs_focus_line s diff xk yk)⟩

theorem hs_focus_ray (s : hs_focus Q e o)
    (g : hs_col_action Q G) (ov : G o v) (miss : ¬ Aligned Q f v) :
    ∃ p, ¬ Origin Q p ∧ ∀ {i j}, G i j → (Q i p ↔ Aligned Q f j) := by
  obtain ⟨p,np,read⟩ := hs_focus_pull (x := o) (y := f) s g ov
    (fun h => miss ((hs_col_pivot s.2.1).mp h))
  exact ⟨p,np,fun ij => (read ij).trans (hs_col_pivot s.2.1)⟩

/-- Move the blank onto one of two disjoint columns. The other
    becomes a column missing a whole ray. -/
theorem hs_focus_empty (s : hs_focus Q e o) (axial : ∃ x y, Aligned Q x y ∧ Q x y) :
    ∃ x p, ¬ Origin Q x ∧ ¬ Origin Q p ∧ sx_quiet Q x p := by
  have ne := hs_focus_live s
  obtain ⟨u,nu,eu,diff⟩ := hs_focus_rich s axial ne
  obtain ⟨v,b,ve,be,vb⟩ := hs_focus_wide s axial ne
  have disjoint {t : X} (te : Q t e) : ¬ Q t u :=
    fun tu => diff (ge_touch eu (s.1 _ _ te) (s.1 _ _ tu))
  obtain ⟨_,g,ov⟩ := hs_focus_hom s v
  obtain ⟨x,xb⟩ := g.2.1 b
  have nx : ¬ Origin Q x := fun z => vb ((hs_focus_transport s g ov xb).mp (hs_shift_blank s.2.1 z))
  obtain ⟨p,np,read⟩ := hs_focus_column s axial g ov nu (disjoint ve)
  refine ⟨x,p,nx,np,?_⟩
  intro t r pt
  obtain ⟨a,ta⟩ := g.1 t
  have tri := (g.2.2 ov xb ta).mp ((hs_col_pivot s.2.1).mpr (rw_align r))
  exact disjoint ((hs_focus_line s vb ve be).mp tri) ((read ta).mp (s.1 _ _ pt))

#print axioms hs_focus_pull
#print axioms hs_focus_column
#print axioms hs_focus_ray
#print axioms hs_focus_empty
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
