import ReturnCompareIndex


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

/-- Pointwise agreement suffices to carry the response test from one
    description of the observed points to the other. -/
theorem rv_transfer {A B : X → Prop} (same : ∀ x, A x ↔ B x)
    (test : (∃ b, rv_top K A b) → rv_reply K A)
    (top : ∃ b, rv_top K B b) : rv_reply K B := by
  obtain ⟨b,up⟩ := top
  obtain ⟨x,reply⟩ := test ⟨b,fun z az => up z ((same z).mp az)⟩
  exact ⟨x,fun t => (reply t).trans
    ⟨fun a z bz => a z ((same z).mpr bz),fun a z az => a z ((same z).mp az)⟩⟩

/-- Assign each numbered stage to its unique tick. The points seen
    across these ticks are exactly the points of the original stages. -/
theorem rv_internal (r : ReturnsAt K e f o) {S : Nat → X → Prop} (stages : rv_stages K S) :
    ∃ B, rv_growth K B ∧ ∀ x, (∃ n, S n x) ↔ rv_seen K B x := by
  obtain ⟨I,seq,_,tick,all,inject,step⟩ := rv_indices r
  let B := fun i x => ∃ n, I n i ∧ S n x
  have atIndex {n : Nat} {i : X} (ix : I n i) (x : X) : B i x ↔ S n x := by
    refine ⟨?_,fun sx => ⟨n,ix,sx⟩⟩
    rintro ⟨m,jx,sx⟩
    exact inject m n i jx ix ▸ sx
  have growth : rv_growth K B := by
    refine ⟨?_,?_,?_⟩
    · intro i ti
      obtain ⟨n,ix⟩ := all i ti
      obtain ⟨x,sx,top⟩ := stages.1 n
      exact ⟨x,(atIndex ix x).mpr sx,fun y by' => top y ((atIndex ix y).mp by')⟩
    · intro i j ti move x bx
      obtain ⟨n,ix⟩ := all i ti
      have jx := (step n i j ix).mpr move
      exact (atIndex jx x).mpr (stages.2.1 n x ((atIndex ix x).mp bx))
    intro i j ti move
    obtain ⟨n,ix⟩ := all i ti
    obtain ⟨x,sx,above⟩ := stages.2.2 n
    exact ⟨x,(atIndex ((step n i j ix).mpr move) x).mpr sx,
      fun y by' => above y ((atIndex ix y).mp by')⟩
  refine ⟨B,growth,?_⟩
  intro x
  constructor
  · rintro ⟨n,sx⟩
    obtain ⟨i,ix,_⟩ := seq n
    exact ⟨i,tick n i ix,n,ix,sx⟩
  rintro ⟨_,_,n,_,sx⟩
  exact ⟨n,sx⟩

/-- Both descriptions of the stages preserve all upper comparisons. -/
theorem rv_clock (r : ReturnsAt K e f o) : rv_return K ↔ rv_numbered K := by
  constructor
  · intro law S stages
    obtain ⟨B,growth,same⟩ := rv_internal r stages
    exact rv_transfer (fun x => (same x).symm) (law B growth)
  obtain ⟨I,seq,_,tick,all,_,step⟩ := rv_indices r
  intro law S growth
  let B := fun n x => ∃ i, I n i ∧ S i x
  have atTick {n : Nat} {i : X} (ix : I n i) (x : X) : B n x ↔ S i x := by
    refine ⟨?_,fun sx => ⟨i,ix,sx⟩⟩
    rintro ⟨j,jx,sx⟩
    obtain ⟨_,_,only⟩ := seq n
    exact (only j jx).trans (only i ix).symm ▸ sx
  have stages : rv_stages K B := by
    refine ⟨?_,?_,?_⟩
    · intro n
      obtain ⟨i,ix,_⟩ := seq n
      obtain ⟨x,sx,top⟩ := growth.1 i (tick n i ix)
      exact ⟨x,(atTick ix x).mpr sx,fun y by' => top y ((atTick ix y).mp by')⟩
    · rintro n x ⟨i,ix,sx⟩
      obtain ⟨j,jx,_⟩ := seq (n+1)
      exact ⟨j,jx,growth.2.1 i j (tick n i ix) ((step n i j ix).mp jx) x sx⟩
    intro n
    obtain ⟨i,ix,_⟩ := seq n
    obtain ⟨j,jx,_⟩ := seq (n+1)
    obtain ⟨x,sx,above⟩ := growth.2.2 i j (tick n i ix) ((step n i j ix).mp jx)
    exact ⟨x,(atTick jx x).mpr sx,fun y by' => above y ((atTick ix y).mp by')⟩
  apply rv_transfer _ (law B stages)
  intro x
  constructor
  · rintro ⟨n,i,ix,sx⟩
    exact ⟨i,tick n i ix,sx⟩
  rintro ⟨i,ti,sx⟩
  obtain ⟨n,ix⟩ := all i ti
  exact ⟨n,i,ix,sx⟩

#print axioms rv_transfer
#print axioms rv_internal
#print axioms rv_clock
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
