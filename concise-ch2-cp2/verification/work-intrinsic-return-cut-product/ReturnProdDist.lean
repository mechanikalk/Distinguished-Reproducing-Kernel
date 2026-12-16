import ReturnProdDistRaw
import ReturnProdAssoc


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
variable {E F O I J : Y} {U : X → Prop} {V W : X → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}



/-- A bound on the sum of product cuts holds for every raw sum
    multiplied by one common nonnegative member of W. The multiplicative
    residual extends that comparison to the hull of sums. Conversely,
    the larger of two multipliers in W witnesses the required bound. -/
theorem pm_distrib (h : rf_law Q e o) (s : Start Q e f o)
    (u : mc_pos Q e f o U) (v : mc_pos Q e f o V) (w : mc_pos Q e f o W) :
    pm_mul Q e f o (mc_sum Q e f U V) W x ↔
      mc_sum Q e f (pm_mul Q e f o U W) (pm_mul Q e f o V W) x := by
  have p := s.1.spine
  have g := Seed.moves p.incidence p.moves
  let D := fun k => ∃ a b, U a ∧ V b ∧ Plus Q e f a b k
  have fixed : ∀ k, D k → Adjoint Q e f k k := by
    rintro _ ⟨_,_,ua,vb,ab⟩
    exact (mc_fixed u.1 ua).add p (mc_fixed v.1 vb) ab ab
  have pop : D o := ⟨o,o,u.2,v.2,g.plus_zero (adjoint_zero p).1 p.origin⟩
  refine ⟨?_,pm_dist_backward h s u v w⟩
  rintro ⟨fx,below⟩
  refine ⟨fx,fun t top => below t ⟨top.1,?_⟩⟩
  rintro z ⟨k,y,hk,ok,wy,oy,ky⟩
  refine (pm_residual h s fixed pop oy top.1).mpr ?_ k z hk ok ky
  rintro l d ⟨a,b,ua,vb,ab⟩ _ ly
  have ry := (mc_fixed w.1 wy).1
  obtain ⟨i,ay⟩ := p.product (mc_fixed u.1 ua).1 ry
  obtain ⟨j,by'⟩ := p.product (mc_fixed v.1 vb).1 ry
  exact top.2 d ⟨i,j,pm_dist_factor h s u w ua wy oy ay,pm_dist_factor h s v w vb wy oy by',
    p.right_dist ab ay by' ly⟩

#print axioms pm_distrib
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
