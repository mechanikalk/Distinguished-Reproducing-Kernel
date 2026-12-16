import ReturnGeneratedStages
import ReturnGeneratedTower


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


open Concise.FieldModel
variable {G H : Type} [Base G] [Base H]
variable {P : G → X → Prop} {a₁ a₂ a₃ : G}
open Concise.FieldModel.Ordered

/-- Read a constructed number by any finite representative. -/
def ge_read (Q : X → X → Prop) (e f o : X) (u : series.Limit) (x : X) :=
  ∃ (n : Nat) (a : series.At n) (P : series.At n → X → Prop),
    ge_ordered Q e f o P ∧ P a x ∧ series.atStage n a = u

/-- Passing to a later stage leaves every earlier reading unchanged. -/
theorem ge_raise (s : Start Q e f o) {n m : Nat} (le : n ≤ m)
    {P : series.At n → X → Prop} (y : ge_ordered Q e f o P)
    {a : series.At n} (i : P a x) :
    ∃ b : series.At m, series.atStage m b = series.atStage n a ∧
      ∀ T : series.At m → X → Prop, ge_ordered Q e f o T → T b x := by
  induction le with
  | refl =>
    refine ⟨a,rfl,?_⟩
    intro T t
    obtain ⟨z,j⟩ := t.1.1 a
    exact (ge_agree s n t y j i) ▸ j
  | @step k _ ih =>
    obtain ⟨b,eq,j⟩ := ih
    exact ⟨(series.emb k).send b,(series.embed_next k b).trans eq,
      fun _ w => j _ (ge_restrict (series.emb k) (fun a => (reflects k a).mpr) w)⟩

variable {α β γ : series.Limit}

theorem ge_read_single (h : rf_law Q e o) (s : Start Q e f o)
    (i : ge_read Q e f o α x) (j : ge_read Q e f o α y) : x=y := by
  obtain ⟨n,a,P,m,i,eq⟩ := i
  obtain ⟨l,b,W,k,j,ew⟩ := j
  obtain ⟨a',ea,u⟩ := ge_raise s (Nat.le_add_right n l) m i
  obtain ⟨b',eb,v⟩ := ge_raise s (Nat.le_add_left l n) k j
  obtain ⟨T,t⟩ := ge_stage h s (n+l)
  have ab := series.at_inj (n+l) ((ea.trans eq).trans (eb.trans ew).symm)
  exact ge_single t.1 (u T t) (ab.symm ▸ v T t)

theorem ge_at (h : rf_law Q e o) (s : Start Q e f o) {n : Nat}
    {P : series.At n → X → Prop} (m : ge_ordered Q e f o P)
    {a : series.At n} : ge_read Q e f o (series.atStage n a) x ↔ P a x := by
  refine ⟨fun i => ?_,fun i => ⟨n,a,P,m,i,rfl⟩⟩
  obtain ⟨y,j⟩ := m.1.1 a
  exact (ge_read_single h s ⟨n,a,P,m,j,rfl⟩ i) ▸ j

theorem ge_total (h : rf_law Q e o) (s : Start Q e f o) (α : series.Limit) :
    ∃ x, ge_read Q e f o α x := by
  obtain ⟨n,a,rfl⟩ := series.represent α
  obtain ⟨P,m⟩ := ge_stage h s n
  obtain ⟨x,i⟩ := m.1.1 a
  exact ⟨x,n,a,P,m,i,rfl⟩

theorem ge_read_inj (h : rf_law Q e o) (s : Start Q e f o)
    (i : ge_read Q e f o α x) (j : ge_read Q e f o β x) : α=β := by
  obtain ⟨n,a,b,rfl,rfl⟩ := series.represent2 α β
  obtain ⟨P,m⟩ := ge_stage h s n
  exact congrArg (series.atStage n) (ge_inj s m.1 ((ge_at h s m).mp i) ((ge_at h s m).mp j))

#print axioms ge_read
#print axioms ge_raise
#print axioms ge_read_single
#print axioms ge_at
#print axioms ge_total
#print axioms ge_read_inj
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
