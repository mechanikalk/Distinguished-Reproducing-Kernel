import SignedColMotion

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

/-- No input of the recovered slide can stay on its row.
    Transfer a hypothetical fixed reading to a point touching f.
    Both axial readings there would be fixed, which is impossible. -/
theorem hs_col_nofix (s : hs_local_plane Q e o f R) (m : Slide Q f N)
    (oe : N o e) (xy : N x y) : ¬ SameRow Q x y := by
  intro fixed
  obtain ⟨ne,nf,_⟩ := hs_shift_marks s
  obtain ⟨t,_,ft⟩ := (s.2.2.2.2.2.1 f).resolve_right s.2.2.2.2.1
  have p := pmx_of m.toParallel
  obtain ⟨u,uf,xu⟩ := hs_shift_meet s p oe ne (hs_shift_axial s) (s.1 _ _ ft) x
  obtain ⟨v,uv⟩ := m.toParallel.total u
  have yv := (m.toParallel.compare ne xy uv).mp xu
  have same : Same Q e u v := fun a r =>
    (xu a r).symm.trans ((fixed a).trans (yv a r))
  obtain ⟨_,d,ou⟩ := hs_shift_all s p oe u
  have row := detects_row (hs_shift_detect s (hs_shift_axial s)) s.1 s.2.1 nf ne d ou
    (m.along uv) same
  exact hs_shift_no_fixed s m.toParallel oe uf uv row

/-- Exhibit a point outside the line of any two different rows.
    This gives a positive witness distinguishing the two inputs. -/
theorem hs_col_outside (s : hs_local_plane Q e o f R)
    (hom : ∀ x, ∃ G, hs_col_action Q G ∧ G o x)
    (diff : ¬ SameRow Q x y) : ∃ z, ¬ hs_col Q x y z := by
  obtain ⟨_,g,ox⟩ := hom x
  obtain ⟨a,ay⟩ := g.2.1 y
  have na : ¬ Origin Q a := fun h =>
    diff ((hs_col_transport s hom g ox ay).mp (hs_shift_blank s.2.1 h))
  obtain ⟨b,_,_,_,off⟩ := hs_col_perp s na
  obtain ⟨z,bz⟩ := g.1 b
  exact ⟨z,fun h => off ((hs_col_pivot s.2.1).mp ((g.2.2 ox ay bz).mpr h))⟩

/-- One symmetry can move all rows. The entire clause on the left
    refers only to the ternary relation and the action on its names. -/
theorem hs_col_free (s : hs_local_plane Q e o f R) :
    (∃ G, hs_col_action Q G ∧ ∀ x y, G x y → ∃ z, ¬ hs_col Q x y z) ↔
      ∀ x, ∃ G, hs_col_action Q G ∧ G o x := by
  constructor
  · rintro ⟨G,g,move⟩
    obtain ⟨x,ox⟩ := g.1 o
    obtain ⟨z,off⟩ := move o x ox
    exact hs_col_transitive s g s.2.1 ox
      (fun h => off ((hs_col_pivot s.2.1).mpr (hs_col_blank h z)))
  intro hom
  obtain ⟨m,oe⟩ := hs_shift_generated s ((hs_col_points s).mp hom)
  exact ⟨_,hs_col_flat s m.toParallel,fun _ _ xy =>
    hs_col_outside s hom (hs_col_nofix s m oe xy)⟩

/-- The whole collinearity group is transitive as soon as its
    members collectively move all points in the observable test. -/
theorem hs_col_collective (s : hs_local_plane Q e o f R) :
    (∀ x, ∃ G y z, hs_col_action Q G ∧ G x y ∧ ¬ hs_col Q x y z) ↔
    (∃ G, hs_col_action Q G ∧ ∀ x y, G x y → ∃ z, ¬ hs_col Q x y z) := by
  constructor
  · intro all
    obtain ⟨_,y,z,g,oy,off⟩ := all o
    exact (hs_col_free s).mpr (hs_col_transitive s g s.2.1 oy
      (fun h => off ((hs_col_pivot s.2.1).mpr (hs_col_blank h z))))
  rintro ⟨G,g,move⟩ x
  obtain ⟨y,xy⟩ := g.1 x
  obtain ⟨z,off⟩ := move x y xy
  exact ⟨G,y,z,g,xy,off⟩

/-- Without a slide, each live row already has a witness
    separating it from an image. For a blank, this local test
    propagates to all inputs. -/
theorem hs_col_local (s : hs_local_plane Q e o f R) (x : X) :
    (∃ G y z, hs_col_action Q G ∧ G x y ∧ ¬ hs_col Q x y z) ↔
      (¬ Origin Q x ∨ ∀ a, ∃ G b c, hs_col_action Q G ∧ G a b ∧ ¬ hs_col Q a b c) := by
  constructor
  · rintro ⟨G,y,z,g,xy,off⟩
    rcases hs_col_status s x with blank|nx
    · have ny : ¬ Origin Q y :=
        fun h => off ((hs_col_pivot blank).mpr (hs_col_blank h z))
      exact .inr ((hs_col_collective s).mpr
        ((hs_col_free s).mpr (hs_col_transitive s g blank xy ny)))
    exact .inl nx
  rintro (nx|all)
  · obtain ⟨y,ny,_,_,off⟩ := hs_col_perp s nx
    obtain ⟨_,p,ex⟩ := hs_col_live s nx
    obtain ⟨_,q,ey⟩ := hs_col_live s ny
    refine ⟨_,y,o,hs_col_chain (hs_col_flip p) q,⟨e,ex,ey⟩,?_⟩
    intro col
    rcases hs_col_read.mp col with ⟨al,_⟩|⟨t,_,_,ot⟩
    · exact off al
    exact s.2.1 t ot
  exact all x

#print axioms hs_col_nofix
#print axioms hs_col_outside
#print axioms hs_col_free
#print axioms hs_col_collective
#print axioms hs_col_local
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
