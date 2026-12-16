import ReturnSubplaneGap
import ReturnSubplaneFeedback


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

/-- One particular finite observation in a growing solution crosses the
    boundary of every copy of the reference. The root itself eventually
    belongs to every later state, outside even the least part closed
    under the signed evaluations and their measurements. -/
theorem gp_strict :
    ∃ (X Y : Type) (Q : X → X → Prop) (e f o : X) (C D : Y → Y → Y → Prop)
      (E F O r d : Y) (A : Nat → Y → Prop) (U : Y → Prop),
      rf_solution Q e (Dual Q e true) (Dual Q e false) ∧ Start Q e f o ∧
      ge_exhaustive Q e f o ∧ cu_history C D E F O A ∧
      (∃ T, gp_copy Q e C D E T) ∧
      gp_closed (Links C) E F O U ∧ gp_outputs (Links C) E U ∧
      (∀ y, U y ↔ ∀ V, gp_closed (Links C) E F O V → V y) ∧
      Plus (Links C) E F E E d ∧ U d ∧
      Adjoint (Links C) E F r r ∧ (∃ b, Times (Links C) E F r r b ∧ Times (Links C) E F b r d) ∧
      (¬ U r) ∧ (∃ n, ∀ m, n ≤ m → A m r) ∧
      ∃ n i j, A n i ∧ A n j ∧ A n d ∧ C i j d ∧
        ∀ T, gp_copy Q e C D E T →
          (∃ x, T x d) ∧ (¬ ∃ x, T x r) ∧ ((∃ x, T x i) → ¬ ∃ y, T y j) := by
  obtain ⟨X,Q,e,f,o,h,s,a,b,no,all⟩ := gp_universal
  obtain ⟨Y,C,D,E,F,O,A,k,r,y,d,adj,miss,sq,cu,add,n,i,j,ni,nj,nd,hit⟩ := ge_strict
  have t := k.2.2.1
  obtain ⟨G,g,_⟩ := all Y (Links C) E C D k.2.2.2.1
  obtain ⟨U,v,tests,least,fixed⟩ := gp_stable k.2.1 t
  have outside : ¬ U r := fun l => miss ((fixed r adj).mp l)
  refine ⟨X,Y,Q,e,f,o,C,D,E,F,O,r,d,A,U,b,s,a,k,⟨_,g⟩,v,tests,least,add,v.2.1 v.1 v.1 add,
    adj,⟨_,sq,cu⟩,outside,?_,n,i,j,ni,nj,nd,hit,?_⟩
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,cover,_⟩ := k
    obtain ⟨l,w⟩ := cover _ (Release.single r)
    exact ⟨l,fun m le => w m le r rfl⟩
  intro T m
  obtain ⟨x,_,xd⟩ := gp_double s t m.1 m.2.1 m.2.2.2.2.2.1.1 add
  exact ⟨⟨x,xd⟩,gp_omit s t no m.1 m.2.1 m.2.2.2.2.2.1.1
    m.2.2.2.2.2.1.2.2.1 sq cu add,gp_mixed h s t no m add hit⟩

#print axioms gp_strict
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
