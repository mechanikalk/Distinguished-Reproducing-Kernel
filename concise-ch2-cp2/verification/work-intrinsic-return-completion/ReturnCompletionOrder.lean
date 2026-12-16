import ReturnCompletionBase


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

theorem lub_flip (xi : lub_match Q e f R E F T x I) :
    lub_match R E F Q e f (Reverse T) I x :=
  ⟨xi.2.1,xi.1,fun a => (xi.2.2 a).symm⟩

theorem lub_generated (h : rf_law Q e o) (s : Start Q e f o)
    (_k : rf_law R E O) (t : Start R E F O)
    (m : ge_match Q e f o R E F O T) (xi : T x I) :
    lub_match Q e f R E F T x I := by
  refine ⟨cb_real s (m.1 xi).1,cb_real t (m.1 xi).2,?_⟩
  intro a b ab
  have keep := ge_match_order_iff h s t m ab xi
  constructor
  · intro u
    exact lub_lt t (keep.mp (lub_le s u)) (fun eq =>
      u.2 (ge_match_injective s t m (eq ▸ ab : T a I) xi))
  intro u
  exact lub_lt s (keep.mpr (lub_le t u)) (fun eq =>
    u.2 (ge_match_single s t m (eq ▸ ab : T x b) xi))

theorem lub_reflect (h : rf_law Q e o) (s : Start Q e f o)
    (p : lub_dense Q e f o)
    (ax : Adjoint Q e f x x) (ay : Adjoint Q e f y y)
    (sub : ∀ z, cb_constructible Q e f o z → NormLess Q e z x → NormLess Q e z y) :
    NormBelow Q e f x y := by
  rcases lub_cases h s ay ax with u|u
  · exact False.elim (p ay ax u (fun z cz yz zx => lub_absurd s (sub z cz zx) (lub_le s yz)))
  exact u

theorem lub_unique (k : rf_law R E O) (t : Start R E F O) (q : lub_dense R E F O)
    (m : ge_match Q e f o R E F O T)
    (xi : lub_match Q e f R E F T x I) (xj : lub_match Q e f R E F T x J) : I=J := by
  have eq (z) (cz : cb_constructible R E F O z) : NormLess R E z I ↔ NormLess R E z J := by
    obtain ⟨_,a⟩ := m.2.2.1 z cz
    exact (xi.2.2 a).symm.trans (xj.2.2 a)
  exact norm_antisymm t.1.spine
    (lub_reflect k t q xi.2.1 xj.2.1 (fun _ c => (eq _ c).mp))
    (lub_reflect k t q xj.2.1 xi.2.1 (fun _ c => (eq _ c).mpr))

theorem lub_compare_le (h : rf_law Q e o) (s : Start Q e f o)
    (k : rf_law R E O) (t : Start R E F O)
    (p : lub_dense Q e f o) (q : lub_dense R E F O)
    (m : ge_match Q e f o R E F O T)
    (xi : lub_match Q e f R E F T x I) (yj : lub_match Q e f R E F T y J) :
    NormBelow Q e f x y ↔ NormBelow R E F I J := by
  constructor
  · intro a
    apply lub_reflect k t q xi.2.1 yj.2.1
    intro z cz zi
    obtain ⟨_,w⟩ := m.2.2.1 z cz
    exact (yj.2.2 w).mp (norm_strict_left s.1.spine s.from_contact ((xi.2.2 w).mpr zi) a)
  intro a
  apply lub_reflect h s p xi.1 yj.1
  intro z cz zx
  obtain ⟨_,w⟩ := m.2.1 z cz
  exact (yj.2.2 w).mpr (norm_strict_left t.1.spine t.from_contact ((xi.2.2 w).mp zx) a)

theorem lub_compare (h : rf_law Q e o) (s : Start Q e f o)
    (k : rf_law R E O) (t : Start R E F O)
    (p : lub_dense Q e f o) (q : lub_dense R E F O)
    (m : ge_match Q e f o R E F O T)
    (xi : lub_match Q e f R E F T x I) (yj : lub_match Q e f R E F T y J) :
    NormLess Q e x y ↔ NormLess R E I J := by
  have eq := lub_compare_le h s k t p q m xi yj
  have back := lub_compare_le h s k t p q m yj xi
  constructor
  · intro a
    exact lub_lt t (eq.mp (lub_le s a)) (fun u =>
      lub_absurd s a (back.mpr (u ▸ norm_refl t.1.spine xi.2.1.1)))
  intro a
  exact lub_lt s (eq.mpr (lub_le t a)) (fun u =>
    lub_absurd t a (back.mp (u ▸ norm_refl s.1.spine xi.1.1)))

#print axioms lub_flip
#print axioms lub_generated
#print axioms lub_reflect
#print axioms lub_unique
#print axioms lub_compare_le
#print axioms lub_compare
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
