import ReturnLimitHistory
import ReturnLimitSplit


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

/-- Express a full answer as one and the same entry value in both
    unit columns, tested against every admissible upper probe. -/
def lim_joint (K L : X → X → X → Prop) (e : X) :=
  ∃ o, Origin (Links K) o ∧
  ∀ S : Nat → X → Prop,
    (∀ n z, S n z → ∃ x, Projective.quadrance (Links K) e true o x z) →
    (∀ n, ∃ z, S n z ∧ ∀ w, S n w → NormTest (Links K) e w z) →
    (∀ n z, S n z → S (n+1) z) →
    (∀ n, ∃ z, S (n+1) z ∧ ∀ w, S n w → ¬ NormTest (Links K) e z w) →
    ∃ a x y, K x e a ∧ L y e a ∧ lub_cap (Links K) e o a ∧ ∀ b, lub_cap (Links K) e o b →
      (NormTest (Links K) e a b ↔ ∀ n z, S n z → NormTest (Links K) e z b)

theorem lim_joint_iff (h : rf_solution Q e K L) :
    lim_joint K L e ↔ lim_table K e := by
  constructor
  · rintro ⟨o,z,all⟩
    refine ⟨o,z,?_⟩
    intro S r p u g
    obtain ⟨a,_,_,_,_,ca,t⟩ := all S r p u g
    exact ⟨a,ca,t⟩
  intro c
  obtain ⟨o,z,all⟩ := c
  refine ⟨o,z,?_⟩
  intro S r p u g
  obtain ⟨a,ca,t⟩ := all S r p u g
  obtain ⟨⟨x,k⟩,y,l⟩ := lim_labels h ⟨o,z,all⟩ z ca
  exact ⟨a,x,y,k,l,ca,t⟩

/-- Even the part of the test with the individual answers supplied is
    refuted by each exhaustive history. No logical principle is used. -/
theorem lim_unready {A : Nat → X → Prop} (j : cu_history K L e f o A) :
    ¬ lim_ready K e := by
  rintro ⟨v,z,ready⟩
  have h := j.2.2.2.1
  have s := j.2.2.1
  have eq := s.1.spine.pin z
  subst v
  obtain ⟨S,i,read,step,finite,no⟩ := lim_history j
  have val : ∀ n z, S n z → ∃ x, Projective.quadrance (Links K) e true o x z := by
    intro n w nw
    obtain ⟨x,k,_⟩ := read n w nw
    exact ⟨x,((gp_frame_native h).1 _ _ _).mp k⟩
  obtain ⟨B,vals,top,keep,grow,same⟩ := lim_prefix s S i val step
  have decide : ∀ b, lub_cap (Links K) e o b →
      (∀ n z, B n z → NormTest (Links K) e z b) ∨
      ¬ (∀ n z, B n z → NormTest (Links K) e z b) := by
    intro b cb
    obtain ⟨n,a,_,_,na,_,_,good,_⟩ := finite _ (Release.single b) (fun _ t => t.symm ▸ cb)
    have equiv := (good b rfl cb).trans (same b).symm
    exact (lim_decide h z (.inl (val n a na)) cb).elim
      (fun t => .inl (equiv.mp t)) (fun t => .inr (fun u => t (equiv.mpr u)))
  obtain ⟨a,ca,answer⟩ := ready B vals top keep grow decide
  exact no ⟨a,ca,fun b _ cb => (answer b cb).trans (same b)⟩

theorem lim_two :
    ∃ (X Y : Type) (K L : X → X → X → Prop) (C D : Y → Y → Y → Prop)
      (e f o : X) (E F O : Y) (S : Nat → X → Prop) (A : Nat → Y → Prop),
      cu_history K L e f o S ∧ cu_history C D E F O A ∧
      ¬ cb_target K e ∧ cb_target C E ∧
      lim_failure K L e o S ∧ lim_failure C D E O A ∧ ¬ lim_ready K e ∧ ¬ lim_ready C E := by
  obtain ⟨X,Y,K,L,C,D,e,f,o,E,F,O,S,A,h,k,miss,hit,_⟩ := lub_counter
  exact ⟨X,Y,K,L,C,D,e,f,o,E,F,O,S,A,h,k,miss,hit,lim_history h,lim_history k,lim_unready h,lim_unready k⟩

#print axioms lim_joint
#print axioms lim_joint_iff
#print axioms lim_unready
#print axioms lim_two
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
