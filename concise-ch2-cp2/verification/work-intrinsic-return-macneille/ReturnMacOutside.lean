import ReturnMacField
import ReturnMacFirst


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


variable {A B : X → X → X → X → Prop} {r q : X}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}

/-- The target unit and doubled unit lie inside any copy. If the
    smaller plane omits that output, any diagonal input producing it
    in the larger plane must lie outside the copy. -/
theorem mc_outside (h : rf_law (Links K) e o) (s : Start (Links K) e f o)
    (r : ReturnsAt K e f o) (obs : rf_observe (Links K) e K L) (miss : ¬ cb_target K e)
    (k : rf_law (Links C) E O) (t : Start (Links C) E F O)
    (r' : ReturnsAt C E F O) (obs' : rf_observe (Links C) E C D')
    (hit : cb_target C E) (copy : gp_copy (Links K) e C D' E T)
    (two : Plus (Links K) e f e e d) (two' : Plus (Links C) E F E E d') :
    T d d' ∧ (∃ y, C y y d') ∧ (∃ y, UnitInterior (Links C) y ∧ D' y y d') ∧
      ∀ y, (C y y d' ∨ D' y y d') → ¬ ∃ x, T x y := by
  have p := s.1.spine
  have q := t.1.spine
  obtain ⟨z,dz⟩ := copy.1 d
  have carry := copy.2.2.2.2.2.1.1 copy.2.1 copy.2.1 dz
  have sum := (q.incidence.projective_plus q.moves _ _ _).mp
    (carry.mp ((p.incidence.projective_plus p.moves _ _ _).mpr two))
  have dd : T d d' := (Seed.moves q.incidence q.moves).single q.origin sum two' ▸ dz
  have a := mc_two h s r obs two
  have b := mc_two k t r' obs' two'
  obtain ⟨c,g⟩ := (rf_seen (rf_forward h).1).mp obs
  refine ⟨dd,b.1.mp hit,b.2.1.mp hit,?_⟩
  rintro y (hy|hy) ⟨x,i⟩
  · exact miss (a.1.mpr ⟨x,(c x x d).mpr ((copy.2.2.2.1 i i dd).mpr hy)⟩)
  exact miss (a.2.2.mpr ⟨x,x,(g x x d).mpr ((copy.2.2.2.2.1 i i dd).mpr hy)⟩)

/-- For the doubled unit the root cut exists unconditionally in the
    frame. Whether it has a point is exactly the output question. -/
theorem mc_two_root (h : rf_law (Links K) e o) (s : Start (Links K) e f o)
    (r : ReturnsAt K e f o) (obs : rf_observe (Links K) e K L)
    (two : Plus (Links K) e f e e d) :
    ∃ U, mc_pos (Links K) e f o U ∧
      mc_cubes (Links K) e f o U (mc_point (Links K) e f d) ∧
      (mc_real (Links K) e f U ↔ cb_target K e) := by
  have od := norm_trans s.1.spine s.from_contact (lub_le s (lub_unit_positive s))
    (lub_le s (hr_raise s two))
  obtain ⟨U,u,c,_⟩ := mc_root h s (mc_pos_point s od)
  exact ⟨U,u,c,(mc_principal_root h s od u c).trans
    (((mc_output h s obs d).2).symm.trans (mc_two h s r obs two).2.2.symm)⟩

#print axioms mc_outside
#print axioms mc_two_root
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
