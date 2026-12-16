import ReturnProdBasic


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

variable {V W Z : X → Prop}

/-- Even a one-sided bound on the product forces positive evidence
    in the first factor. Make the second bound strictly positive. -/
theorem pm_witness (s : Start Q e f o) (u : mc_pos Q e f o U) (v : mc_pos Q e f o V)
    (unit : pm_mul Q e f o U V e) : pm_live Q e o U := by
  have p := s.1.spine
  obtain ⟨a,up⟩ := v.1.2.1
  obtain ⟨b,ae⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin up.1.1 (adjoint_unit p).1
  have ab := hr_raise s ae
  have ob := norm_strict_right p s.from_contact (up.2 o v.2) ab
  have fb := mc_right s (adjoint_zero p) (lub_le s ob)
  have ub : lub_upper Q e f V b := ⟨fb,fun y vy =>
    norm_trans p s.from_contact (up.2 y vy) (lub_le s ab)⟩
  have nb := lub_live s ob
  obtain ⟨d,_,_,bd,_,_⟩ := p.two_sided_inverse fb.1 nb
  have od := lub_pos_inv s ob bd
  refine ⟨d,(u.1.2.2 d).mpr ⟨mc_right s (adjoint_zero p) (lub_le s od),?_⟩,od⟩
  intro x top
  obtain ⟨y,xb⟩ := p.product top.1.1 fb.1
  exact (norm_mul_iff p (unit_central (cx_ab s)) (lub_cone s (lub_le s ob)) nb bd
    (cx_ab s xb)).mp (unit.2 y (pm_bound s top ub xb))

theorem pm_zero_iff (h : rf_law Q e o) (s : Start Q e f o) (u : mc_pos Q e f o U) :
    (∀ x, U x ↔ mc_point Q e f o x) ↔ ¬ pm_live Q e o U := by
  constructor
  · rintro zero ⟨x,ux,ox⟩
    exact lub_absurd s ox ((zero x).mp ux)
  intro no x
  refine ⟨?_,mc_down s u.1 u.2⟩
  intro ux
  exact (lub_cases h s (adjoint_zero s.1.spine) (mc_fixed u.1 ux)).resolve_left
    (fun ox => no ⟨x,ux,ox⟩)

#print axioms pm_witness
#print axioms pm_zero_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
