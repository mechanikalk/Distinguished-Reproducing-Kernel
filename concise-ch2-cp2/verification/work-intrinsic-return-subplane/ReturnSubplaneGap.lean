import ReturnSubplaneUniversal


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

/-- The doubled unit belongs to the image of every comparison that is
    total at the source and carries the unit and addition. -/
theorem gp_double (s : Start Q e f o) (t : Start R E F O)
    (a : ∀ x, ∃ y, T x y) (one : T e E)
    (add : ir_carry T (Projective.plus Q e) (Projective.plus R E))
    (v : Plus R E F E E d') : ∃ d, Plus Q e f e e d ∧ T d d' := by
  have p := s.1.spine
  have b := t.1.spine
  obtain ⟨d,u⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin
    (show Radial Q e e from .inl rfl) (.inl rfl)
  obtain ⟨w,l⟩ := a d
  have k := (add one one l).mp ((p.incidence.projective_plus p.moves _ _ _).mpr u)
  exact ⟨d,u,(b.incidence.single b.moves ((b.incidence.projective_plus b.moves _ _ _).mp k) v) ▸ l⟩

/-- None of the target's cube roots of two can come from a source
    without such a root. A preimage of the root alone would suffice
    to reconstruct its square and hence the whole equation. -/
theorem gp_omit (s : Start Q e f o) (t : Start R E F O) (no : ¬ cb_cube Q e f)
    (a : ∀ x, ∃ y, T x y) (one : T e E)
    (add : ir_carry T (Projective.plus Q e) (Projective.plus R E))
    (mul : ir_carry T (Projective.times Q e) (Projective.times R E))
    (sq : Times R E F x' x' y') (cu : Times R E F y' x' d') (v : Plus R E F E E d') :
    ¬ ∃ x, T x x' := by
  rintro ⟨x,i⟩
  have p := s.1.spine
  have b := t.1.spine
  have left := p.incidence.projective_times p.moves
  have right := b.incidence.projective_times b.moves
  have rx := ((mul i one i).mpr ((right _ _ _).mpr (b.unit_right (product_axes sq).1))).1
  obtain ⟨z,l⟩ := p.product rx rx
  obtain ⟨w,k⟩ := a z
  have r := (right _ _ _).mp ((mul i i k).mp ((left _ _ _).mpr l))
  have j : T z y' := (b.incidence.rays.single r sq) ▸ k
  obtain ⟨d,u,dd⟩ := gp_double s t a one add v
  exact no ⟨x,z,d,l,(left _ _ _).mp ((mul j i dd).mpr ((right _ _ _).mpr cu)),u⟩

/-- No two image points can output the doubled unit if it is missing
    from the entire range of the source compact table. -/
theorem gp_mixed (h : rf_law Q e o) (s : Start Q e f o) (t : Start (Links C) E F O)
    (no : ¬ cb_cube Q e f) (m : gp_copy Q e C D' E T)
    (v : Plus (Links C) E F E E d') (hit : C x' y' d') :
    (∃ x, T x x') → ¬ ∃ y, T y y' := by
  rintro ⟨x,i⟩ ⟨y,j⟩
  obtain ⟨d,u,dd⟩ := gp_double s t m.1 m.2.1 m.2.2.2.2.2.1.1 v
  have b := (m.2.2.2.1 i j dd).mpr hit
  have eq := (sx_dual s).2.1
  have q := s.1.spine
  have point := (q.incidence.projective_plus q.moves _ _ _).mpr u
  have br : Bridge Q (Links (Dual Q e true)) Eq := by
    refine ⟨fun x => ⟨x,rfl⟩,fun x => ⟨x,rfl⟩,?_⟩
    rintro _ _ _ _ rfl rfl
    exact eq _ _
  have plus : ir_carry Eq (Projective.plus Q e) (Projective.plus (Links (Dual Q e true)) e) :=
    (ir_carry_operations s.1.axis (rf_again (tn_direct h)).1.1 br (show e=e from rfl)).1
  exact no ((cb_image_start s).mp ⟨x,y,d,(plus rfl rfl rfl).mp point,b⟩)

#print axioms gp_double
#print axioms gp_omit
#print axioms gp_mixed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
