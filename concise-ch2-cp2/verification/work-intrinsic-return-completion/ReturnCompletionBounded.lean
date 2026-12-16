import ReturnCompletionOrder
import ReturnCompletionDecided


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

/-- Map the generated probes below x and take their supremum.
    This construction needs actual bounds only for the unit interval. -/
theorem lub_bounded (h : rf_law Q e o) (s : Start Q e f o)
    (k : rf_law R E O) (t : Start R E F O)
    (p : lub_dense Q e f o)
    (m : ge_match Q e f o R E F O T)
    (full : lub_decided R E F O) (ax : Adjoint Q e f x x)
    (ox : NormBelow Q e f o x) (xe : NormBelow Q e f x e) :
    ∃ I, lub_match Q e f R E F T x I := by
  let P := fun b => ∃ a, T a b ∧ NormBelow Q e f a x
  obtain ⟨unit,zero⟩ := ge_match_unit s t m
  have fix : ∀ b, P b → cb_constructible R E F O b := by
    rintro b ⟨_,ab,_⟩
    exact (m.1 ab).2
  have decide : ∀ b, cb_constructible R E F O b → P b ∨ ¬ P b := by
    intro b cb
    obtain ⟨a,ab⟩ := m.2.2.1 b cb
    rcases lub_decide_le h s (cb_real s (m.1 ab).1) ax with l|l
    · exact .inl ⟨a,ab,l⟩
    apply Or.inr
    rintro ⟨w,wb,wx⟩
    exact l (ge_match_injective s t m wb ab ▸ wx)
  have bound : lub_upper R E F P E := by
    refine ⟨adjoint_unit t.1.spine,?_⟩
    rintro b ⟨a,ab,ax⟩
    exact ge_match_order h s t m ab unit (norm_trans s.1.spine s.from_contact ax xe)
  obtain ⟨I,g,least⟩ := full P fix decide ⟨O,o,zero,ox⟩ ⟨E,bound⟩
  refine ⟨I,ax,g.1,?_⟩
  intro a b ab
  have fa := cb_real s (m.1 ab).1
  have fb := cb_real t (m.1 ab).2
  constructor
  · intro ax'
    rcases lub_cases k t fb g.1 with w|w
    · exact w
    exfalso
    apply p fa ax ax'
    intro z cz az zx
    obtain ⟨v,zv⟩ := m.2.1 z cz
    have le := norm_trans t.1.spine t.from_contact (g.2 v ⟨z,zv,lub_le s zx⟩) w
    exact lub_absurd s az ((ge_match_order_iff h s t m zv ab).mpr le)
  intro bi
  rcases lub_cases h s fa ax with w|w
  · exact w
  exfalso
  apply lub_absurd t bi
  refine least b ⟨fb,?_⟩
  rintro v ⟨z,zv,zx⟩
  exact ge_match_order h s t m zv ab (norm_trans s.1.spine s.from_contact zx w)

#print axioms lub_bounded
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
