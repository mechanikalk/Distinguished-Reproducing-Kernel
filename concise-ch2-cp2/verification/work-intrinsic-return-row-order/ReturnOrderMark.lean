import ReturnOrderLogic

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

variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
variable {L : X → X → X → Prop}
/-- The same unit row is visible on either table. -/
theorem rmark_unit (s : au_solution Q e K L) :
    (AtUnit K x ↔ SameRow Q x e) ∧ (AtUnit L x ↔ SameRow Q x e) := by
  obtain ⟨o,f,M,D,P,w,k,l⟩ := au_criterion.mp s
  have unit {U : X → X → X → Prop} (t : ReadsBit U True x ↔ rbit_read Q e o True x) :
      AtUnit U x ↔ SameRow Q x e := by
    constructor
    · intro a
      exact (t.mp ⟨.inr a,fun _ => a,fun _ => True.intro⟩).2.mp True.intro
    intro a
    exact (t.mpr (rbit_shift w (rbit_one True.intro) Iff.rfl (am_rev a))).2.mp True.intro
  exact ⟨unit (rbit_both w k l).1,unit (rbit_both w k l).2⟩

/-- Independent marks, relations and partners, with just one common
    table. The shared table forces agreement on the unit. -/
theorem rmark_shared {U' : X → X → X → Prop} (s : au_solution Q e K L)
    (t : au_solution N a K U' ∨ au_solution N a U' K) :
    SameRow Q a e ∧ SameRow N e a := by
  have eq {x} : AtUnit K x ↔ SameRow N x a :=
    t.elim (fun h => (rmark_unit h).1) (fun h => (rmark_unit h).2)
  exact ⟨(rmark_unit s).1.mp (eq.mpr am_refl),eq.mp ((rmark_unit s).1.mpr am_refl)⟩

theorem rmark_axis (s : au_solution Q e K L) (t : au_solution N a K L) :
    SameRow Q a e ∧ SameRow N e a ∧
    ∃ o, Origin Q o ∧ (Equivalent N Q ∨ Equivalent N (po_flip Q o)) := by
  obtain ⟨a1,a2⟩ := rmark_shared s (.inl t)
  obtain ⟨o,f,M,D,P,w,k,l⟩ := au_criterion.mp s
  refine ⟨a1,a2,o,ra_origin w,?_⟩
  rcases au_pair w k l with ⟨u,v⟩|⟨u,v⟩ <;> rcases t with ⟨d,_⟩|⟨d,_⟩
  · exact .inl (fun x y => (d x y).trans (u x y).symm)
  · exact .inr (fun x y => (d x y).trans (v x y).symm)
  · exact .inr (fun x y => (d x y).trans (v x y).symm)
  exact .inl (fun x y => (d x y).trans (u x y).symm)

#print axioms rmark_unit
#print axioms rmark_shared
#print axioms rmark_axis
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
