import ReturnProdBase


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

variable {V W Z P H J : X → Prop}

theorem pm_zero_pos (s : Start Q e f o) : mc_pos Q e f o (mc_point Q e f o) :=
  mc_pos_point s (norm_refl s.1.spine (adjoint_zero s.1.spine).1)

theorem pm_unit_pos (s : Start Q e f o) : mc_pos Q e f o (mc_point Q e f e) :=
  mc_pos_point s (lub_le s (lub_unit_positive s))

theorem pm_sum_pos (s : Start Q e f o) (u : mc_pos Q e f o U) (v : mc_pos Q e f o V) :
    mc_pos Q e f o (mc_sum Q e f U V) :=
  ⟨mc_sum_state s u.1 v.1,mc_sum_intro s u.1 v.1 u.2 v.2
    ((Seed.moves s.1.spine.incidence s.1.spine.moves).plus_zero
      (adjoint_zero s.1.spine).1 s.1.spine.origin)⟩

theorem pm_sub (i : ∀ x, U x → W x) (j : ∀ y, V y → Z y) :
    ∀ x, pm_mul Q e f o U V x → pm_mul Q e f o W Z x := by
  intro x hx
  refine ⟨hx.1,fun b up => hx.2 b ⟨up.1,?_⟩⟩
  rintro z ⟨a,c,ua,oa,vc,oc,ac⟩
  exact up.2 z ⟨a,c,i a ua,oa,j c vc,oc,ac⟩

theorem pm_congr (i : ∀ x, U x ↔ W x) (j : ∀ y, V y ↔ Z y) (x : X) :
    pm_mul Q e f o U V x ↔ pm_mul Q e f o W Z x :=
  ⟨pm_sub (fun a => (i a).mp) (fun b => (j b).mp) x,
    pm_sub (fun a => (i a).mpr) (fun b => (j b).mpr) x⟩

theorem pm_point (s : Start Q e f o) (ox : NormBelow Q e f o x)
    (oy : NormBelow Q e f o y) (xy : Times Q e f x y z) :
    pm_mul Q e f o (mc_point Q e f x) (mc_point Q e f y) t ↔ mc_point Q e f z t := by
  have p := s.1.spine
  have fx := mc_right s (adjoint_zero p) ox
  have fy := mc_right s (adjoint_zero p) oy
  have ux : lub_upper Q e f (mc_point Q e f x) x := ⟨fx,fun _ i => i⟩
  have vy : lub_upper Q e f (mc_point Q e f y) y := ⟨fy,fun _ i => i⟩
  refine ⟨fun v => v.2 z (pm_bound s ux vy xy),?_⟩
  exact fun tz => mc_down s (pm_pos s (mc_pos_point s ox) (mc_pos_point s oy)).1
    (pm_intro s (norm_refl p fx.1) ox (norm_refl p fy.1) oy xy) tz

theorem pm_one (h : rf_law Q e o) (s : Start Q e f o) (u : mc_pos Q e f o U) :
    pm_mul Q e f o U (mc_point Q e f e) x ↔ U x := by
  have p := s.1.spine
  have oe := lub_le s (lub_unit_positive s)
  have ee := adjoint_unit p
  have unit : lub_upper Q e f (mc_point Q e f e) e := ⟨ee,fun _ i => i⟩
  constructor
  · intro hit
    refine (u.1.2.2 x).mpr ⟨hit.1,fun b up => hit.2 b ?_⟩
    exact pm_bound s up unit (p.unit_right up.1.1)
  intro ux
  have prod := pm_pos s u (pm_unit_pos s)
  have fx := mc_fixed u.1 ux
  have step : ∀ a, U a → NormBelow Q e f o a →
      pm_mul Q e f o U (mc_point Q e f e) a :=
    fun a ua oa => pm_intro s ua oa (norm_refl p ee.1) oe (p.unit_right (mc_fixed u.1 ua).1)
  rcases lub_total h s (adjoint_zero p) fx with ox|xo
  · exact step x ux ox
  exact mc_down s prod.1 prod.2 xo

#print axioms pm_zero_pos
#print axioms pm_unit_pos
#print axioms pm_sum_pos
#print axioms pm_sub
#print axioms pm_congr
#print axioms pm_point
#print axioms pm_one
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
