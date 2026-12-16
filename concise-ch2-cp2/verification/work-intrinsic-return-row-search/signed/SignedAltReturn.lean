import SignedAltGrid
import SignedAltRectangle
import InterTables
import UnitSelect
import UnitReturn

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

/-- Normalize only after the incidence grid has been built. -/
theorem hs_alt_normal (raw : il_raw Q e o f M P) :
    ∃ i K L, rax_solution Q i K L := by
  obtain ⟨a,b,_,_,_,w⟩ := ixc_pointed.mp ⟨o,f,M,P,raw⟩
  obtain ⟨i,_,_,_,_,_,_,_,j,S,T,_,marked⟩ := un_select w
  have ready : rw_at Q i := ⟨a,j,S,_,T,marked⟩
  exact ⟨i,un_support.mp ready⟩

theorem hs_alt_forward (s : hs_local_plane Q e o f R)
    (move : ∀ x, ∃ G y z, hs_col_action Q G ∧ G x y ∧ ¬ hs_col Q x y z)
    (nk : ¬ Origin Q k) (test : hs_interchange Q k)
    (sec : hs_sections Q S) (hit : S x y) :
    ∃ i K L, rax_solution Q i K L := by
  obtain ⟨_,_,_,raw⟩ := hs_alt_unmarked s move nk test sec hit
  exact hs_alt_normal raw

theorem hs_alt_from_order (s : hs_local_plane Q e o f R)
    (move : ∀ x, ∃ G y z, hs_col_action Q G ∧ G x y ∧ ¬ hs_col Q x y z)
    (nk : ¬ Origin Q k) (test : hs_interchange Q k) (comm : hs_pair_order Q) :
    ∃ i K L, rax_solution Q i K L := by
  have hom := (hs_col_free s).mp ((hs_col_collective s).mp move)
  obtain ⟨l,T,p⟩ := hs_local_any s nk
  obtain ⟨_,_,raw⟩ := hs_alt_grid p hom test comm
  exact hs_alt_normal raw


/-- No axial access, order law, second predicate or global
    perpendicular action is supplied to this construction. -/
theorem hs_rectangle_forward
    (base :
    (∀ x y, Q x y → Q y x) ∧ Origin Q o ∧ (∃ R, Bridge Q Q R ∧ R f e) ∧
    sx_quiet Q f e ∧ ¬ Aligned Q e f ∧
    (∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x) ∧
    (∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a) ∧ hs_rectangle Q e)
    (move : ∀ x, ∃ G y z, hs_col_action Q G ∧ G x y ∧ ¬ hs_col Q x y z) :
    ∃ i K L, rax_solution Q i K L := by
  obtain ⟨sym,zero,⟨R,d,fe⟩,quiet,off,cover,turn,joint⟩ := base
  have test := hs_rectangle_single joint
  have s : hs_local_plane Q e o f R :=
    ⟨sym,zero,⟨d,quiet⟩,fe,off,cover,turn,fun al => hs_orbit_axes zero test al⟩
  have ne := (hs_shift_marks s).1
  have comm : hs_pair_order Q := fun h m xa ab xc cd => hs_rectangle_order sym zero (fun all => off (all f)) ne joint h m xa ab xc cd
  exact hs_alt_from_order s move ne test comm

#print axioms hs_alt_normal
#print axioms hs_alt_forward
#print axioms hs_alt_from_order
#print axioms hs_rectangle_forward
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
