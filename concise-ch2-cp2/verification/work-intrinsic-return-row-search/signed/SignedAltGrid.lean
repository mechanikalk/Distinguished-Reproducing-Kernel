import SignedAltCorner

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

/-- Rebuild the entire grid using the contact test at just one
    perpendicular pair. The order law can be obtained independently
    from one occupied predicate before using the shared column. -/
theorem hs_alt_grid (s : hs_local_plane Q e o f R)
    (hom : ∀ x, ∃ G, hs_col_action Q G ∧ G o x)
    (test : hs_interchange Q e) (comm : hs_pair_order Q) :
    ∃ M P, il_raw Q e o f M P := by
  obtain ⟨m,oe⟩ := hs_shift_generated s ((hs_col_points s).mp hom)
  obtain ⟨k,ek,hit⟩ := hs_col_axis s (hs_shift_marks s).1
  have off : ¬ ∀ y, Aligned Q e y := fun all => s.2.2.2.2.1 (all f)
  have roots : ∀ a, Aligned Q e a → Origin Q a ∨
      ∃ H J i, pmv_pair Q H J ∧ H e i ∧ H i a := by
    intro a al
    rcases hs_orbit_roots s.1 s.2.1 off test a al with blank|⟨H,J,i,h,ei,ia⟩
    · exact .inl blank
    exact .inr ⟨H,J,i,pmv_of h,ei,ia⟩
  have phase := hs_alt_phase s m oe test comm
  obtain ⟨P,grid⟩ := hs_order_grid s.1 comm s.2.1 off phase roots
  obtain ⟨ne,nf,ef,_⟩ := hs_shift_marks s
  have line := fun u => (hs_shift_line s u).mpr
  have cuts := hs_local_split s
  obtain ⟨sym,zero,_,_,_,cover,turn,axes⟩ := s
  obtain ⟨M,p,me,step⟩ := hs_access_step sym zero m oe axes off cover turn
    line cuts ek (sym _ _ hit)
  exact ⟨M,P,sym,p,me,ef,nf,step,grid⟩

/-- The axis for the shared input can be selected independently
    of the initial geometry, reference pair and incidences of S. -/
theorem hs_alt_unmarked (s : hs_local_plane Q e o f R)
    (move : ∀ x, ∃ G y z, hs_col_action Q G ∧ G x y ∧ ¬ hs_col Q x y z)
    (nk : ¬ Origin Q k) (test : hs_interchange Q k)
    (sec : hs_sections Q S) (hit : S x y) :
    ∃ l M P, il_raw Q k o l M P := by
  have hom := (hs_col_free s).mp ((hs_col_collective s).mp move)
  have comm : hs_pair_order Q := fun h m xa ab xc cd => hs_alt_order s hom sec hit h m xa ab xc cd
  obtain ⟨l,T,p⟩ := hs_local_any s nk
  exact ⟨l,hs_alt_grid p hom test comm⟩

#print axioms hs_alt_grid
#print axioms hs_alt_unmarked
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
