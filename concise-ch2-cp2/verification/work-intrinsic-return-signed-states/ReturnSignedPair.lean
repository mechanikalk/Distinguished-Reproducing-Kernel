import ReturnSignedGap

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
variable {E F O I J : Y} {U : X → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}
variable {V W Z P H J A₁ B₁ A₂ B₂ : X → Prop}
variable {G G' : (X → Prop) → X → Prop}

/-- The two inequivalent examples contain genuinely signed, invertible
    states outside the represented scalar lines. They agree on the
    condition for representing all the nonnegative idempotents. -/
theorem sd_pair :
    ∃ (X Y : Type) (K L : X → X → X → Prop) (C D : Y → Y → Y → Prop)
      (e f o d : X) (E F O b : Y) (S : Nat → X → Prop) (A : Nat → Y → Prop)
      (G : X → Y → Prop),
      hr_gap K L e f o S ∧ hr_gap C D E F O A ∧
      gp_copy (Links K) e C D E G ∧ G d b ∧
      Plus (Links K) e f e e d ∧ Plus (Links C) E F E E b ∧
      ¬ bs_open (Links K) L d ∧ bs_axis (Links C) E D b ∧
      (¬ hr_hit (Links K) e o ∧
        (sd_fixed (Links K) e f o ↔ ∀ P : Prop, ¬ P ∨ ¬ ¬ P) ∧
        ∃ U V, mc_state (Links K) e f U ∧ mc_state (Links K) e f V ∧
          ¬ U o ∧ ¬ V o ∧
          sd_eq (sd_mul (Links K) e f o U V) (mc_point (Links K) e f e) ∧
          ¬ mc_real (Links K) e f U ∧ ¬ mc_real (Links K) e f V) ∧
      (¬ hr_hit (Links C) E O ∧
        (sd_fixed (Links C) E F O ↔ ∀ P : Prop, ¬ P ∨ ¬ ¬ P) ∧
        ∃ U V, mc_state (Links C) E F U ∧ mc_state (Links C) E F V ∧
          ¬ U O ∧ ¬ V O ∧
          sd_eq (sd_mul (Links C) E F O U V) (mc_point (Links C) E F E) ∧
          ¬ mc_real (Links C) E F U ∧ ¬ mc_real (Links C) E F V) := by
  obtain ⟨X,Y,K,L,C,D,e,f,o,d,_,E,F,O,b,_,S,A,G,_,_,_,_,p,q,copy,db,dd,bb,_,_,no,_,yes,_⟩ :=
    bs_pair
  exact ⟨X,Y,K,L,C,D,e,f,o,d,E,F,O,b,S,A,G,p,q,copy,db,dd,bb,no,yes,sd_gap p,sd_gap q⟩

#print axioms sd_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
