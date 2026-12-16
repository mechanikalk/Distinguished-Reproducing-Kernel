import ProbeDecide
import TrackModels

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

variable {p q r s n g : X}

open Concise.ContactInput
variable {τ : Nat → Bool}

/-- Both endpoints, the order of all stages and the truth conditions
    for the upper endpoint refer to one fixed pair of tables. -/
def pg_spectrum (Q : X → X → Prop) (e o d c : X) (K L : X → X → X → Prop) :=
  IntrinsicSum Q e e d ∧ cq_cube Q e o d c ∧ ro_less Q e o d c ∧
    ∀ τ : Nat → Bool,
      cq_regular Q e o (pg_range Q e o d K L τ) ∧
      (∀ j, ∃ x, pg_sample Q e o d K L τ j x) ∧
      (∀ j x y, pg_sample Q e o d K L τ j x → pg_sample Q e o d K L τ j y →
        SameRow Q x y) ∧
      (∀ j k x y, j < k → pg_sample Q e o d K L τ j x → pg_sample Q e o d K L τ k y →
        ro_less Q e o x y) ∧
      (∀ j x, pg_sample Q e o d K L τ j x → (ro_less Q e o d x ↔ pg_seen τ j)) ∧
      ((∃ x, pg_range Q e o d K L τ x ∧ ro_less Q e o d x) ↔ pg_hit τ) ∧
      (cq_lub Q e o (pg_range Q e o d K L τ) c ↔ ¬ ¬ pg_hit τ) ∧
      (pg_reach Q e o (pg_range Q e o d K L τ) c ↔ pg_hit τ)

theorem pg_collect (w : rw_marked Q e o f M D P) (r : Concise.ContactInput.readings Q e K L)
    (ee : IntrinsicSum Q e e d) (dc : cq_cube Q e o d c) (marks : tr_marks Q e o) :
    pg_spectrum Q e o d c K L := by
  have h := (trq_close_marks w r ee).mpr marks
  exact ⟨ee,dc,pc_two_lt w ee dc,fun τ =>
    ⟨pg_regular w r ee h τ,pg_exists w r ee τ,fun _ _ _ => pg_same w r ee,
    fun _ _ _ _ => pg_order w r ee,fun _ _ h => (pg_location w r ee dc h).2.2.1,
    pg_cross w r ee τ,pg_endpoint w r ee dc h τ⟩⟩

theorem pg_cases (p : pg_spectrum Q e o d c K L) (τ : Nat → Bool) :
    (cq_lub Q e o (pg_range Q e o d K L τ) c ↔ ¬ ¬ pg_hit τ) ∧
    (pg_reach Q e o (pg_range Q e o d K L τ) c ↔ pg_hit τ) :=
  (p.2.2.2 τ).2.2.2.2.2.2

/-- The construction works with the same readout both in a solution
    omitting 2 from the unit columns and in one containing it. -/
theorem pg_models :
    ∃ (X Y : Type) (K L : X → X → X → Prop) (U V : Y → Y → Y → Prop)
      (e o d c : X) (i j u v : Y),
      trq_history K L e o d
        (pg_spectrum (Links K) e o d c K L ∧ (¬ ∃ x, K x e d) ∧ (¬ ∃ x, L x e d)) ∧
      trq_history U V i j u
        (pg_spectrum (Links U) i j u v U V ∧ (∃ x, U x i u) ∧ (∃ x, V x i u)) := by
  obtain ⟨X,Y,K,L,U,V,e,o,_,_,i,j,_,_,_,_,_,_,_,_,w,z,_,_,r,t,m,n,miss,hit,⟨_,h⟩,⟨_,k⟩⟩ := tmh_pair
  obtain ⟨d,ee⟩ := (an_group w).reversible.total e e
  obtain ⟨u,ii⟩ := (an_group z).reversible.total i i
  obtain ⟨c,dc⟩ := cq_eval w (trq_two w ee)
  obtain ⟨v,uv⟩ := cq_eval z (trq_two z ii)
  obtain ⟨ka,la,_⟩ := trq_output_iff w r ee m
  obtain ⟨ub,vb,_⟩ := trq_output_iff z t ii n
  exact ⟨X,Y,K,L,U,V,e,o,d,c,i,j,u,v,
    trq_record w r ee h m ⟨pg_collect w r ee dc m,fun a => miss (ka.mpr a),fun a => miss (la.mpr a)⟩,
    trq_record z t ii k n ⟨pg_collect z t ii uv n,ub.mp hit,vb.mp hit⟩⟩

#print axioms pg_spectrum
#print axioms pg_collect
#print axioms pg_cases
#print axioms pg_models
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
