import ReturnMacRootImage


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



/-- Equality of the outputs in every cubic membership test is
    equivalent to the impossibility of an open nonnegative interval
    devoid of cubes. This direction of uniqueness alone needs a
    separation argument. No choice of a cube in each gap is required. -/
theorem mc_root_criterion (h : rf_law Q e o) (s : Start Q e f o) :
    (∀ U V W, mc_pos Q e f o U → mc_pos Q e f o V → mc_pos Q e f o W →
      mc_cubes Q e f o U V → mc_cubes Q e f o U W → ∀ y, V y ↔ W y) ↔
    (∀ a b, NormBelow Q e f o a → NormLess Q e a b →
      (∀ x j c, NormBelow Q e f o x → Times Q e f x x j → Times Q e f j x c →
        NormLess Q e a c → NormLess Q e c b → False) → False) := by
  have p := s.1.spine
  have fo := adjoint_zero p
  constructor
  · intro unique a b oa ab absent
    have fa := mc_right s fo oa
    have fb := mc_right s fa (lub_le s ab)
    obtain ⟨m,_,fm,am,mb,_⟩ := dy_middle s fa fb ab
    have va : mc_pos Q e f o (mc_point Q e f a) := ⟨mc_principal s fa,oa⟩
    have vm : mc_pos Q e f o (mc_point Q e f m) :=
      ⟨mc_principal s fm,norm_trans p s.from_contact oa (lub_le s am)⟩
    obtain ⟨U,u,left,_⟩ := mc_root h s va
    have right : mc_cubes Q e f o U (mc_point Q e f m) := by
      intro x j c ox xx jx
      apply (left x j c ox xx jx).trans
      refine ⟨fun ca => norm_trans p s.from_contact ca (lub_le s am),?_⟩
      intro cm
      exact (lub_cases h s fa (mc_left s fm cm)).resolve_left
        (fun ac => absent x j c ox xx jx ac (norm_strict_right p s.from_contact cm mb))
    exact lub_absurd s am ((unique _ _ _ u va vm left right m).mpr (norm_refl p fm.1))
  intro dense U V W _ v w left right
  have compare {A B : X → Prop} (a : mc_pos Q e f o A) (b : mc_pos Q e f o B)
      (l : mc_cubes Q e f o U A) (r : mc_cubes Q e f o U B) (y : X) (ay : A y) : B y := by
    have fy := mc_fixed a.1 ay
    apply (b.1.2.2 y).mpr
    refine ⟨fy,?_⟩
    intro t top
    rcases lub_cases h s top.1 fy with ty|yt
    · apply False.elim
      apply dense t y (top.2 o b.2) ty
      intro x j c ox xx jx tc cy
      have ac := mc_down s a.1 ay (lub_le s cy)
      have bc := (r x j c ox xx jx).mp ((l x j c ox xx jx).mpr ac)
      exact lub_absurd s tc (top.2 c bc)
    exact yt
  exact fun y => ⟨compare v w left right y,compare w v right left y⟩

#print axioms mc_root_criterion
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
