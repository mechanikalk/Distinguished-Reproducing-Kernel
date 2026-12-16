import SignedShiftSlide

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

/-- A displacement of any blank row to any live row suffices.
    The selected axes and the initial displacement can be unrelated. -/
theorem hs_shift_construct (s : hs_local_plane Q e o f R)
    (move : ∃ N x y, pmx_map Q N ∧ Origin Q x ∧ N x y ∧ ¬ Origin Q y) :
    ∃ M, Slide Q f M ∧ M o e := by
  obtain ⟨N,x,y,n,z,xy,live⟩ := move
  obtain ⟨T,t,oe⟩ := hs_shift_target s n z xy live
  obtain ⟨H,_,_,oo,slide⟩ := hs_shift_correct s t oe
  exact ⟨Chain H T,slide,o,oo,oe⟩

/-- Every y has a predecessor with the same transverse readings
    that avoids every common contact of e and y. The conclusion
    mentions just the original relation and the two directions. -/
theorem hs_shift_avoid (s : hs_local_plane Q e o f R)
    (move : ∃ N x y, pmx_map Q N ∧ Origin Q x ∧ N x y ∧ ¬ Origin Q y) (y : X) :
    ∃ u, Same Q f u y ∧ ∀ k, Q e k → Q y k → ¬ Q u k := by
  obtain ⟨M,slide,oe⟩ := hs_shift_construct s move
  obtain ⟨u,uy⟩ := slide.toParallel.onto y
  refine ⟨u,slide.along uy,?_⟩
  intro k ek yk uk
  have nk : ¬ Origin Q k := fun z => z e (s.1 _ _ ek)
  have ou := (slide.toParallel.compare nk oe uy).mpr (rb_shift_meet s.1 ek yk)
  exact s.2.1 k ((ou k (.inl rfl)).mpr uk)

/-- The inverse result applies to the entire family of maps, not
    only those chosen to construct the grid. -/
theorem hs_shift_family (s : hs_local_plane Q e o f R)
    (move : ∃ N x y, pmx_map Q N ∧ Origin Q x ∧ N x y ∧ ¬ Origin Q y) :
    (∀ P, pmx_map Q P ↔ Generation.Parallel Q P) ∧
    (∀ x, ∃ T, Generation.Parallel Q T ∧ T o x) ∧
    ∀ P, pmx_map Q P → ∀ x y u v, P x u → P y v →
      (SameRow Q x y ↔ SameRow Q u v) := by
  obtain ⟨N,x,y,n,z,xy,live⟩ := move
  obtain ⟨M,m,oe⟩ := hs_shift_target s n z xy live
  exact ⟨fun _ => ⟨hs_shift_reflect s m oe,pmx_of⟩,hs_shift_all s m oe,
    fun _ p _ _ _ _ xu yv => (hs_shift_reverse s m oe p).2 xu yv⟩

#print axioms hs_shift_construct
#print axioms hs_shift_avoid
#print axioms hs_shift_family
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
