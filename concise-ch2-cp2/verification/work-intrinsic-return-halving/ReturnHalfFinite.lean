import ReturnHalfDense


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

/-- A simultaneous cell reading strictly inside all requested intervals. -/
def hr_local (K L : X → X → X → Prop) (e : X) (D : X → X → Prop) :=
  ∀ U : X × X → Prop, Batch U → (∀ a b, U (a,b) → D a b) →
    ∃ c u v, K u e c ∧ L v e c ∧
      ∀ a b, U (a,b) → NormLess (Links K) e a c ∧ NormLess (Links K) e c b

/-- Require a pair of actual entries meeting all closed intervals
    when every finite request has an interior reply. -/
def hr_return (K L : X → X → X → Prop) (e o : X) :=
  ∀ D, dy_chain (Links K) e o D → hr_local K L e D →
    ∃ c u v, K u e c ∧ L v e c ∧ dy_common (Links K) e D c

/-- Select a member of the chain contained in every requested interval. -/
theorem hr_smallest (s : Start Q e f o) (d : dy_chain Q e o D)
    (U : X × X → Prop) (small : Batch U) (sub : ∀ a b, U (a,b) → D a b) :
    ∃ x y, D x y ∧ ∀ a b, U (a,b) → NormBelow Q e f a x ∧ NormBelow Q e f y b := by
  have p := s.1.spine
  have test := norm_test p s.from_contact
  obtain ⟨V,ind,eq⟩ := small
  let P := fun T : X × X → Prop => (∀ a b, T (a,b) → D a b) →
    ∃ x y, D x y ∧ ∀ a b, T (a,b) → NormBelow Q e f a x ∧ NormBelow Q e f y b
  have step : ∀ T z, P T → P (fun w => T w ∨ w=z) := by
    rintro T ⟨u,v⟩ ih inside
    obtain ⟨x,y,xy,low⟩ := ih (fun a b ab => inside a b (.inl ab))
    have uv := inside u v (.inr rfl)
    rcases d.2.2.1 x y u v xy uv with l|r
    · refine ⟨u,v,uv,?_⟩
      rintro a b (old|pair)
      · exact ⟨norm_trans p s.from_contact (low a b old).1 ((test _ _).mp l.1),
          norm_trans p s.from_contact ((test _ _).mp l.2) (low a b old).2⟩
      cases pair
      obtain ⟨ou,_,ve⟩ := d.2.1 _ _ uv
      obtain ⟨_,_,_,add⟩ := ou
      obtain ⟨_,_,_,add'⟩ := ve
      exact ⟨norm_refl p add.2.2.1,norm_refl p add'.1⟩
    refine ⟨x,y,xy,?_⟩
    rintro a b (old|pair)
    · exact low a b old
    cases pair
    exact ⟨(test _ _).mp r.1,(test _ _).mp r.2⟩
  obtain ⟨x,y,xy,k⟩ := ind P (fun _ => ⟨o,e,d.1,fun _ _ bad => False.elim bad⟩)
    step (fun a b ab => sub a b ((eq _).mpr ab))
  exact ⟨x,y,xy,fun a b ab => k a b ((eq _).mp ab)⟩

#print axioms hr_local
#print axioms hr_return
#print axioms hr_smallest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
