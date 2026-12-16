import ReturnCompareAvoid
import ReturnCompareStages
import ReturnCompareClock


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

/-- Against any numbered sequence of finite batches we construct
    one growing history whose missing reading avoids every batch. -/
theorem rv_diagonal (h : rf_law (Links K) e o) (s : Start (Links K) e f o)
    (r : ReturnsAt K e f o) (S : Nat → X → Prop) (fin : ∀ n, Batch (S n)) :
    ∃ B, rv_growth K B ∧ rv_top K (rv_seen K B) e ∧
      ∀ n x, S n x → rv_misses K (rv_seen K B) x := by
  obtain ⟨A,i,m,d,side⟩ := rv_avoid h s S fin
  obtain ⟨H,stages,bound,rep,each⟩ := rv_expand s r i m d
  obtain ⟨B,grow,seen⟩ := rv_internal r stages
  refine ⟨B,grow,fun y hy => bound y ((seen y).mpr hy),?_⟩
  intro n x sx
  obtain ⟨a,_,xx,_⟩ := pair_value s.1.spine x x
  rcases side n x a sx xx with ⟨u,au,lt⟩|⟨v,up,lt⟩
  · obtain ⟨y,hy,yy⟩ := each _ _ au
    exact .inl ⟨y,(seen y).mp ⟨_,hy⟩,fun yx => lub_absurd s lt ((rv_le r yy xx).mp yx)⟩
  obtain ⟨t,at0,_⟩ := i 0
  have ov := norm_trans s.1.spine s.from_contact ((lub_radial s).mp (m 0 t at0)).2.1
    (up.2 t ⟨0,at0⟩)
  obtain ⟨y,yy⟩ := rv_realize s ov
  exact .inr ⟨y,fun z hz => (rep yy).mpr up z ((seen z).mpr hz),
    fun xy => lub_absurd s lt ((rv_le r xx yy).mp xy)⟩

theorem rv_exhaustion (h : rf_law (Links K) e o) (s : Start (Links K) e f o)
    (r : ReturnsAt K e f o) (S : Nat → X → Prop) (fin : ∀ n, Batch (S n))
    (all : ∀ x, ∃ n, S n x) : rv_gap K e := by
  obtain ⟨B,grow,bound,miss⟩ := rv_diagonal h s r S fin
  refine ⟨B,grow,bound,(rv_finite_iff h s r).mpr (fun _ u => u),?_⟩
  intro x
  obtain ⟨n,sx⟩ := all x
  exact miss n x sx

theorem rv_history {S : Nat → X → Prop} (j : cu_history K L e f o S) : rv_gap K e := by
  obtain ⟨r,h,s,_,_,_,_,_,_,_,_,_,cover,finite⟩ := j
  apply rv_exhaustion h s r S (fun n => (finite n).1)
  intro x
  obtain ⟨n,all⟩ := cover _ (Release.single x)
  exact ⟨n,all n (Nat.le_refl n) x rfl⟩

#print axioms rv_diagonal
#print axioms rv_exhaustion
#print axioms rv_history
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
