import ReturnProdWitness
import ReturnProdAssoc
import ReturnProdInverse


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

theorem pm_undo (h : rf_law Q e o) (s : Start Q e f o)
    (u : mc_pos Q e f o U) (v : mc_pos Q e f o V) (w : mc_pos Q e f o W)
    (inv : ∀ z, pm_mul Q e f o U W z ↔ mc_point Q e f e z) :
    pm_mul Q e f o W (pm_mul Q e f o U V) x ↔ V x := by
  have i : ∀ z, pm_mul Q e f o W U z ↔ mc_point Q e f e z :=
    fun z => (pm_comm s).trans (inv z)
  exact (pm_assoc s w u v).symm.trans
    ((pm_congr i (fun z => Iff.rfl (a := V z)) x).trans ((pm_comm s).trans (pm_one h s v)))

theorem pm_cancel (h : rf_law Q e o) (s : Start Q e f o) (bd : hr_bounded Q e f)
    (u : mc_pos Q e f o U) (v : mc_pos Q e f o V) (w : mc_pos Q e f o W)
    (live : pm_live Q e o U) :
    (∀ x, pm_mul Q e f o U V x → pm_mul Q e f o U W x) ↔ ∀ x, V x → W x := by
  refine ⟨?_,fun i => pm_sub (fun _ a => a) i⟩
  intro i x vx
  obtain ⟨D,d,_,inv⟩ := pm_inverse h s bd u live
  exact (pm_undo h s u w d inv).mp (pm_sub (fun _ a => a) i x
    ((pm_undo h s u v d inv).mpr vx))

theorem pm_unique (h : rf_law Q e o) (s : Start Q e f o) (bd : hr_bounded Q e f)
    (u : mc_pos Q e f o U) (v : mc_pos Q e f o V) (w : mc_pos Q e f o W)
    (i : ∀ x, pm_mul Q e f o U V x ↔ mc_point Q e f e x)
    (j : ∀ x, pm_mul Q e f o U W x ↔ mc_point Q e f e x) :
    ∀ x, V x ↔ W x := by
  have p := s.1.spine
  have live := pm_witness s u v ((i e).mpr (norm_refl p (adjoint_unit p).1))
  exact fun x => ⟨(pm_cancel h s bd u v w live).mp
    (fun z a => (j z).mpr ((i z).mp a)) x,
    (pm_cancel h s bd u w v live).mp (fun z a => (i z).mpr ((j z).mp a)) x⟩

theorem pm_inverse_iff (h : rf_law Q e o) (s : Start Q e f o) (bd : hr_bounded Q e f)
    (u : mc_pos Q e f o U) :
    pm_live Q e o U ↔ ∃ V, mc_pos Q e f o V ∧
      (∀ z, pm_mul Q e f o U V z ↔ mc_point Q e f e z) ∧
      (∀ z, pm_mul Q e f o V U z ↔ mc_point Q e f e z) ∧
      ∀ W, mc_pos Q e f o W → (∀ z, pm_mul Q e f o U W z ↔ mc_point Q e f e z) →
        ∀ z, W z ↔ V z := by
  constructor
  · intro live
    obtain ⟨V,v,_,i⟩ := pm_inverse h s bd u live
    exact ⟨V,v,i,fun z => (pm_comm s).trans (i z),fun _ w j => pm_unique h s bd u w v j i⟩
  rintro ⟨V,v,i,_⟩
  exact pm_witness s u v ((i e).mpr (norm_refl s.1.spine (adjoint_unit s.1.spine).1))

#print axioms pm_undo
#print axioms pm_cancel
#print axioms pm_unique
#print axioms pm_inverse_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
