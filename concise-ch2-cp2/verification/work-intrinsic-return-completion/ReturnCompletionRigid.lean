import ReturnCompletionProduct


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

variable {W : X → Y → Prop}

theorem lub_extension (h : rf_law Q e o) (s : Start Q e f o)
    (k : rf_law R E O) (t : Start R E F O)
    (m : ge_match Q e f o R E F O T) (n : cx_fixed Q e f R E F W) (xi : W x I) :
    lub_match Q e f R E F T x I := by
  refine ⟨(n.1 xi).1,(n.1 xi).2,?_⟩
  intro a b ab
  have w := ((ge_match_restrict h k s t m n a b).mp ab).1
  have cmp := cb_order_iff h k s t n w xi
  constructor
  · intro l
    exact lub_lt t (cmp.mp (lub_le s l)) (fun eq =>
      l.2 (cx_fixed_injective s.1.spine t.1.spine n (eq ▸ w : W a I) xi))
  intro l
  exact lub_lt s (cmp.mpr (lub_le t l)) (fun eq =>
    l.2 (cx_fixed_single s.1.spine t.1.spine n (eq ▸ w : W x b) xi))

theorem lub_rigid (h : rf_law Q e o) (s : Start Q e f o)
    (k : rf_law R E O) (t : Start R E F O)
    (q : lub_dense R E F O) (m : ge_match Q e f o R E F O T)
    (n : cx_fixed Q e f R E F W) (x : X) (y : Y) :
    W x y ↔ lub_match Q e f R E F T x y := by
  refine ⟨lub_extension h s k t m n,?_⟩
  intro xy
  obtain ⟨_,w⟩ := n.2.1 x xy.1
  exact lub_unique k t q m (lub_extension h s k t m n w) xy ▸ w

/-- Exact comparison criterion for two lines whose generated probes
    separate distinct fixed points. No completeness assumption here. -/
theorem lub_cut_criterion (h : rf_law Q e o) (s : Start Q e f o)
    (k : rf_law R E O) (t : Start R E F O)
    (p : lub_dense Q e f o) (q : lub_dense R E F O)
    (m : ge_match Q e f o R E F O T) :
    (∃ W, cx_fixed Q e f R E F W) ↔
      (∀ x, Adjoint Q e f x x → ∃ I, lub_match Q e f R E F T x I) ∧
      (∀ I, Adjoint R E F I I → ∃ x, lub_match Q e f R E F T x I) := by
  constructor
  · rintro ⟨W,n⟩
    constructor
    · intro x ax
      obtain ⟨_,w⟩ := n.2.1 x ax
      exact ⟨_,lub_extension h s k t m n w⟩
    intro I ai
    obtain ⟨_,w⟩ := n.2.2.1 I ai
    exact ⟨_,lub_extension h s k t m n w⟩
  exact fun r => ⟨_,lub_fixed h s k t p q m r.1 r.2⟩

/-- Uniqueness uses only suprema for decided generated sets.
    The comparison itself is constructed from the marks. -/
theorem lub_canonical (h : rf_law Q e o) (s : Start Q e f o)
    (k : rf_law R E O) (t : Start R E F O)
    (c : lub_decided Q e f o) (d : lub_decided R E F O) :
    ∃ T, cx_fixed Q e f R E F T ∧
      ∀ W, cx_fixed Q e f R E F W → ∀ x y, W x y ↔ T x y := by
  have q : lub_dense R E F O := lub_decided_dense k t d
  have m := ge_pair_match h s k t
  exact ⟨_,lub_full h s k t m c d,fun _ n => lub_rigid h s k t q m n⟩

#print axioms lub_extension
#print axioms lub_rigid
#print axioms lub_cut_criterion
#print axioms lub_canonical
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
