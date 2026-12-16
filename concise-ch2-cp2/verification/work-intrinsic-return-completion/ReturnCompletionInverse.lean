import ReturnCompletionBounded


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

theorem lub_cone (s : Start Q e f o) (l : NormBelow Q e f o x) : SquareValue Q e f x := by
  obtain ⟨z,sz,g⟩ := l
  have p := s.1.spine
  have a := Seed.moves p.incidence p.moves
  exact a.single p.origin (a.plus_zero (norm_square_fixed p sz).1 p.origin)
    (a.commute p.origin g) ▸ sz

theorem lub_nonneg (s : Start Q e f o) (sx : SquareValue Q e f x) :
    NormBelow Q e f o x := by
  have p := s.1.spine
  have g := Seed.moves p.incidence p.moves
  exact ⟨_,sx,g.commute p.origin (g.plus_zero (norm_square_fixed p sx).1 p.origin)⟩

theorem lub_live (s : Start Q e f o) (a : NormLess Q e o x) : ¬ Origin Q x :=
  fun z => a.2 (s.1.spine.pin z).symm

theorem lub_pos_inv (s : Start Q e f o) (a : NormLess Q e o x)
    (b : Times Q e f x y e) : NormLess Q e o y := by
  have p := s.1.spine
  have sq := square_inverse p (unit_central (cx_ab s)) (lub_cone s (lub_le s a)) b
  exact lub_lt s (lub_nonneg s sq) (fun eq =>
    (live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr b) p.unit).2
      (eq ▸ p.origin))

theorem lub_inv_le (s : Start Q e f o) (a : NormLess Q e o x) (b : NormLess Q e o y)
    (xu : Times Q e f x u e) (yv : Times Q e f y v e) :
    NormBelow Q e f x y ↔ NormBelow Q e f v u := by
  have p := s.1.spine
  have nc : NormsCentral Q e f := unit_central (cx_ab s)
  have ov := lub_pos_inv s b yv
  have sx := lub_cone s (lub_le s a)
  have sv := lub_cone s (lub_le s ov)
  obtain ⟨_,xv⟩ := p.product (norm_square_fixed p sx).1 (norm_square_fixed p sv).1
  exact (norm_mul_iff p nc sv (lub_live s ov) (cx_ab s xv) (cx_ab s yv)).symm.trans
    (norm_mul_iff p nc sx (lub_live s a) xv xu)

theorem lub_inv_lt (s : Start Q e f o) (a : NormLess Q e o x) (b : NormLess Q e o y)
    (xu : Times Q e f x u e) (yv : Times Q e f y v e) :
    NormLess Q e x y ↔ NormLess Q e v u := by
  have le := lub_inv_le s a b xu yv
  have ge := lub_inv_le s b a yv xu
  constructor
  · intro i
    exact lub_lt s (le.mp (lub_le s i)) (fun eq =>
      lub_absurd s i (ge.mpr (eq ▸ norm_refl s.1.spine (product_axes yv).2)))
  intro i
  exact lub_lt s (le.mpr (lub_le s i)) (fun eq =>
    lub_absurd s i (ge.mp (eq ▸ norm_refl s.1.spine (product_axes xu).1)))

#print axioms lub_cone
#print axioms lub_nonneg
#print axioms lub_live
#print axioms lub_pos_inv
#print axioms lub_inv_le
#print axioms lub_inv_lt
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
