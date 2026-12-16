import ReturnCompletionInverse
import ReturnCompletionSquare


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

/-- Recover the cut of a reciprocal by comparing it with reciprocals of
    positive generated probes. This avoids choosing any unbounded probe. -/
theorem lub_reciprocal (h : rf_law Q e o) (s : Start Q e f o)
    (k : rf_law R E O) (t : Start R E F O)
    (p : lub_dense Q e f o) (q : lub_dense R E F O)
    (m : ge_match Q e f o R E F O T)
    (xi : lub_match Q e f R E F T x I) (pos : NormLess Q e o x)
    (xy : Times Q e f x y e) (ij : Times R E F I J E) :
    lub_match Q e f R E F T y J := by
  have one := (ge_match_unit s t m).1
  have zero := lub_generated h s k t m (ge_match_unit s t m).2
  have oi := (lub_compare h s k t p q m zero xi).mp pos
  have oy := lub_pos_inv s pos xy
  have oj := lub_pos_inv t oi ij
  refine ⟨norm_square_fixed s.1.spine (lub_cone s (lub_le s oy)),
    norm_square_fixed t.1.spine (lub_cone t (lub_le t oj)),?_⟩
  intro a b ab
  have w := lub_generated h s k t m ab
  rcases lub_cases h s zero.1 w.1 with oa|ao
  · obtain ⟨u,_,au⟩ := cx_hua_reciprocal s.1.spine w.1 (lub_live s oa)
    obtain ⟨v,uv⟩ := m.2.1 u (cb_inv (m.1 ab).1 au)
    have bv := (m.2.2.2.2 ab uv one).mp au
    have ob := (lub_compare h s k t p q m zero w).mp oa
    exact (lub_inv_lt s oa oy au (cx_ab s xy)).trans
      ((lub_compare h s k t p q m xi (lub_generated h s k t m uv)).trans
        (lub_inv_lt t ob oj bv (cx_ab t ij)).symm)
  have bo := (lub_compare_le h s k t p q m w zero).mp ao
  exact ⟨fun _ => norm_strict_right t.1.spine t.from_contact bo oj,
    fun _ => norm_strict_right s.1.spine s.from_contact ao oy⟩

theorem lub_negate (h : rf_law Q e o) (s : Start Q e f o)
    (k : rf_law R E O) (t : Start R E F O)
    (p : lub_dense Q e f o) (q : lub_dense R E F O)
    (m : ge_match Q e f o R E F O T)
    (xi : lub_match Q e f R E F T x I)
    (xy : Plus Q e f x y o) (ij : Plus R E F I J O) :
    lub_match Q e f R E F T y J := by
  refine ⟨norm_fixed_gap s.1.spine xi.1 (adjoint_zero s.1.spine) xy,
    norm_fixed_gap t.1.spine xi.2.1 (adjoint_zero t.1.spine) ij,?_⟩
  intro a b ab
  obtain ⟨u,_,au⟩ := cx_mirror s.1.spine (cb_real s (m.1 ab).1)
  obtain ⟨v,uv⟩ := m.2.1 u (cb_neg (m.1 ab).1 au)
  have bv := (m.2.2.2.1 ab uv (ge_match_unit s t m).2).mp au
  have ua := (Seed.moves s.1.spine.incidence s.1.spine.moves).commute s.1.spine.origin au
  have vb := (Seed.moves t.1.spine.incidence t.1.spine.moves).commute t.1.spine.origin bv
  exact (lub_sq_reverse s ua xy).trans
    ((lub_compare h s k t p q m xi (lub_generated h s k t m uv)).trans
      (lub_sq_reverse t vb ij).symm)

#print axioms lub_reciprocal
#print axioms lub_negate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
