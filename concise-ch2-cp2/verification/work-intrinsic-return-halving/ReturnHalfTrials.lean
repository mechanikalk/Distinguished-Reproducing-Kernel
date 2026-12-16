import ReturnHalfReply
import ReturnHalfMiss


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

theorem hr_endpoints (U : X × X → Prop) (small : Batch U) :
    ∃ V : X → Prop, Batch V ∧ ∀ a b, U (a,b) → V a ∧ V b := by
  obtain ⟨A,ind,eq⟩ := small
  let P := fun B : X × X → Prop =>
    ∃ V : X → Prop, Batch V ∧ ∀ a b, B (a,b) → V a ∧ V b
  have start : P (fun _ => False) :=
    ⟨fun _ => False,⟨_,fun _ z _ => z,fun _ => Iff.rfl⟩,fun _ _ no => False.elim no⟩
  have step : ∀ B x, P B → P (fun y => B y ∨ y=x) := by
    rintro B ⟨a,b⟩ ⟨V,fin,all⟩
    refine ⟨_,Release.insert a (Release.insert b fin),?_⟩
    rintro x y (xy|pair)
    · exact ⟨.inl (.inl (all x y xy).1),.inl (.inl (all x y xy).2)⟩
    cases pair
    exact ⟨.inr rfl,.inl (.inr rfl)⟩
  obtain ⟨V,fin,all⟩ := ind P start step
  exact ⟨V,fin,fun a b ab => all a b ((eq _).mp ab)⟩

/-- The two inputs and the common output, its quadrance witness,
    both marks and all queried endpoints occur together and persist. -/
def hr_trials (K L : X → X → X → Prop) (e o : X) (S : Nat → X → Prop) (D : X → X → Prop) :=
  ∀ U : X × X → Prop, Batch U → (∀ a b, U (a,b) → D a b) →
    ∃ c u v x m, K u e c ∧ L v e c ∧ ReadQ K o x c ∧ ReadQ L o x c ∧
      (∀ a b, U (a,b) → NormLess (Links K) e a c ∧ NormLess (Links K) e c b) ∧
      ∀ n, m ≤ n → S n o ∧ S n e ∧ S n c ∧ S n u ∧ S n v ∧ S n x ∧
        ∀ a b, U (a,b) → S n a ∧ S n b

theorem hr_history {S : Nat → X → Prop} (j : cu_history K L e f o S)
    (bound : hr_bounded (Links K) e f) (d : dy_chain (Links K) e o D)
    (live : ∀ a b, D a b → NormLess (Links K) e a b) :
    hr_trials K L e o S D := by
  intro U small sub
  obtain ⟨c,u,v,x,k,l,q,r,ok⟩ := hr_reply j.2.2.2.1 j.2.1 j.2.2.1 bound d live U small sub
  obtain ⟨V,fin,ends⟩ := hr_endpoints U small
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,cover,_⟩ := j
  obtain ⟨m,keep⟩ := cover _ (Release.insert o (Release.insert e (Release.insert c
    (Release.insert u (Release.insert v (Release.insert x fin))))))
  refine ⟨c,u,v,x,m,k,l,q,r,ok,?_⟩
  intro n le
  have stay := keep n le
  have trace (a : X) (ha : V a) : S n a :=
    stay a (.inl (.inl (.inl (.inl (.inl (.inl ha))))))
  exact ⟨stay _ (.inr rfl),stay _ (.inl (.inr rfl)),stay _ (.inl (.inl (.inr rfl))),
    stay _ (.inl (.inl (.inl (.inr rfl)))),stay _ (.inl (.inl (.inl (.inl (.inr rfl))))),
    stay _ (.inl (.inl (.inl (.inl (.inl (.inr rfl)))))),
    fun a b ab => ⟨trace a (ends a b ab).1,trace b (ends a b ab).2⟩⟩

#print axioms hr_endpoints
#print axioms hr_trials
#print axioms hr_history
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
