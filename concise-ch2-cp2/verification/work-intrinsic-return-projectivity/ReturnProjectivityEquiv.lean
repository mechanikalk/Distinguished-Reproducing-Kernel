import ReturnProjectivityBase


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}


variable {L : X → X → X → Prop}
variable {s n g : X}

/-- Entrywise equivalence of incidence is enough to move the probe tests. -/
theorem pj_pair_change (s : Equivalent Q (Links K)) :
    pj_pair Q M N ↔ pj_pair (Links K) M N :=
  ⟨fun h => ⟨h.1,h.2.1,fun mx ny => probes_under s (h.2.2 mx ny)⟩,
   fun h => ⟨h.1,h.2.1,fun mx ny => probes_under s.reverse (h.2.2 mx ny)⟩⟩

theorem pj_fixes_change (s : Equivalent Q (Links K)) (M : X → X → Prop) (x : X) :
    pj_fixes Q M x ↔ pj_fixes (Links K) M x :=
  exists_congr fun y => and_congr Iff.rfl (aligned_change s x y)

theorem pj_three_change (s : Equivalent Q (Links K)) : pj_three Q ↔ pj_three (Links K) := by
  refine forall_congr' fun M => forall_congr' fun N => imp_congr (pj_pair_change s)
    (forall_congr' fun x => forall_congr' fun y => forall_congr' fun z => ?_)
  apply imp_congr (not_congr (s.origin x))
  apply imp_congr (not_congr (s.origin y))
  apply imp_congr (not_congr (s.origin z))
  apply imp_congr (not_congr (aligned_change s x y))
  apply imp_congr (not_congr (aligned_change s x z))
  apply imp_congr (not_congr (aligned_change s y z))
  apply imp_congr (pj_fixes_change s M x)
  apply imp_congr (pj_fixes_change s M y)
  apply imp_congr (pj_fixes_change s M z)
  exact forall_congr' (pj_fixes_change s M)

theorem pj_one_change (s : Equivalent Q (Links K)) : pj_one Q ↔ pj_one (Links K) :=
  forall_congr' fun _ => forall_congr' fun _ => imp_congr (pj_pair_change s)
    (exists_congr fun x => exists_congr fun y =>
      and_congr (not_congr (s.origin x)) (and_congr Iff.rfl (aligned_change s x y)))

/-- Preserving the probes determines both ordered readings. Conversely,
    the whole-table action recovers the pairing by three cubic samples. -/
theorem pj_kernel_pair (r : ReturnsAt K e f o) :
    pj_pair (Links K) M N ↔ dr_pair K M N := by
  have p := r.spine
  constructor
  · intro h
    refine ⟨h.1,h.2.1,?_⟩
    intro x y u v mx ny z
    obtain ⟨_,_,xy,_⟩ := pair_value p x y
    have uv := pj_read p h mx ny xy
    obtain ⟨_,_,yx,_⟩ := pair_value p y x
    obtain ⟨_,_,vu,_⟩ := pair_value p v u
    obtain rfl := adjoint_unique p (pair_hermitian p xy yx) (pair_hermitian p uv vu)
    exact ⟨⟨fun t => Range.copy_entry r t xy uv,fun t => Range.copy_entry r t uv xy⟩,
      ⟨fun t => Range.copy_entry r t yx vu,fun t => Range.copy_entry r t vu yx⟩⟩
  intro h
  refine ⟨h.1,h.2.1,?_⟩
  intro x y u v mx ny
  obtain ⟨_,_,xy,_⟩ := pair_value p x y
  obtain ⟨_,_,uv,_⟩ := pair_value p u v
  exact (probe_equal p xy uv).mpr (dr_pairing r h mx ny xy uv)

theorem pj_kernel_one (r : ReturnsAt K e f o) : pj_one (Links K) ↔ dr_spectral K :=
  forall_congr' fun _ => forall_congr' fun _ => imp_congr (pj_kernel_pair r) Iff.rfl

#print axioms pj_pair_change
#print axioms pj_fixes_change
#print axioms pj_three_change
#print axioms pj_one_change
#print axioms pj_kernel_pair
#print axioms pj_kernel_one
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
