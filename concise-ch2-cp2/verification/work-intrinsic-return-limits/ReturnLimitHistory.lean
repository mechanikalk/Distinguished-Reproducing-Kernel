import ReturnLimitFinite
import ReturnLimitTable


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

/-- Each finite probe batch receives its final answers from a reading
    realized at a finite state. Its input, output and all the probes
    then persist. No single value answers every probe. -/
def lim_failure (K L : X → X → X → Prop) (e o : X) (A : Nat → X → Prop) :=
  ∃ S : Nat → X → Prop, lim_sequence S ∧
    (∀ n z, S n z → ∃ x, ReadQ K o x z ∧ ReadQ L o x z) ∧
    (∀ n z w, S n z → S (n+1) w → NormLess (Links K) e z w) ∧
    (∀ U, Batch U → (∀ b, U b → lub_cap (Links K) e o b) →
      ∃ n a x m, S n a ∧ ReadQ K o x a ∧ ReadQ L o x a ∧
        lim_agrees (Links K) e o S U a ∧
        ∀ j, m ≤ j → A j o ∧ A j e ∧ A j x ∧ A j a ∧ ∀ b, U b → A j b) ∧
    ¬ ∃ a, lub_cap (Links K) e o a ∧ lim_agrees (Links K) e o S (fun _ => True) a

theorem lim_history {A : Nat → X → Prop} (j : cu_history K L e f o A) :
    lim_failure K L e o A := by
  have h := j.2.2.2.1
  obtain ⟨fin,all⟩ := lub_coverage j
  obtain ⟨S,i,read,step,yes,no⟩ := lim_finite j.2.1 j.2.2.1 A fin all
  obtain ⟨k,_,l,_⟩ := gp_frame_native h
  have both : ∀ n z, S n z → ∃ x, ReadQ K o x z ∧ ReadQ L o x z := by
    intro n z nz
    obtain ⟨x,q⟩ := read n z nz
    exact ⟨x,(k _ _ _).mpr q,(l _ _ _).mpr q⟩
  refine ⟨S,i,both,step,?_,no⟩
  intro U small cap
  obtain ⟨n,ok⟩ := yes U small cap
  obtain ⟨a,na,_⟩ := i n
  obtain ⟨x,q,t⟩ := both n a na
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,cover,_⟩ := j
  obtain ⟨m,later⟩ := cover _ (Release.insert o (Release.insert e
    (Release.insert x (Release.insert a small))))
  refine ⟨n,a,x,m,na,q,t,ok n (Nat.le_refl n) a na,?_⟩
  intro j le
  have p := later j le
  exact ⟨p _ (.inr rfl),p _ (.inl (.inr rfl)),p _ (.inl (.inl (.inr rfl))),
    p _ (.inl (.inl (.inl (.inr rfl)))),fun _ u => p _ (.inl (.inl (.inl (.inl u))))⟩

#print axioms lim_failure
#print axioms lim_history
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
