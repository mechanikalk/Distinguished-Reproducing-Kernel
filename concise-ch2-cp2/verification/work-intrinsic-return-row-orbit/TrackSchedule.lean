import TrackScheduleBase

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

/-- All six labels can simultaneously avoid every row in an old batch,
    even if the starting sample must exceed a specified orbit value. -/
theorem trs_fresh (w : rw_marked Q e o f M D P) (read : Concise.ContactInput.readings Q e K L)
    (ee : IntrinsicSum Q e e d) (batch : Batch S) (seed : trq_orbit Q e o d p) :
    ∃ x y t u a b, trq_orbit Q e o d x ∧ trs_cells Q e o d K L x y t u a b ∧
      ro_less Q e o p x ∧ ∀ z, S z → ¬ SameRow Q x z ∧ ¬ SameRow Q y z ∧ ¬ SameRow Q t z ∧
        ¬ SameRow Q u z ∧ ¬ SameRow Q a z ∧ ¬ SameRow Q b z := by
  have hb := trs_avoid w batch (trs_initial w read ee) (fun _ _ _ _ _ b => b)
    (fun h j l => (trs_distinct w read ee h j l).2.2.2.2.2)
  have ha := trs_avoid w batch hb (fun _ _ _ _ a _ => a)
    (fun h j l => (trs_distinct w read ee h j l).2.2.2.2.1)
  have hu := trs_avoid w batch ha (fun _ _ _ u _ _ => u)
    (fun h j l => (trs_distinct w read ee h j l).2.2.2.1)
  have ht := trs_avoid w batch hu (fun _ _ t _ _ _ => t)
    (fun h j l => (trs_distinct w read ee h j l).2.2.1)
  have hy := trs_avoid w batch ht (fun _ y _ _ _ _ => y)
    (fun h j l => (trs_distinct w read ee h j l).2.1)
  have hx := trs_avoid w batch hy (fun x _ _ _ _ _ => x)
    (fun h j l => (trs_distinct w read ee h j l).1)
  obtain ⟨x,y,t,u,a,b,orbit,lt,c,fx,fy,ft,fu,fa,fb,_⟩ := hx p seed
  exact ⟨x,y,t,u,a,b,orbit,c,lt,fun z old =>
    ⟨fx z old,fy z old,ft z old,fu z old,fa z old,fb z old⟩⟩

/-- One common time bound for both comparison cells and the entire old state. -/
theorem trs_collect {S : Nat → X → Prop} (hist : cu_history K L e g o S)
    (n : Nat) (d x y t u a b : X) :
    ∃ m, n < m ∧ ∀ j, m ≤ j → (∀ z, S n z → S j z) ∧
      S j e ∧ S j o ∧ S j d ∧ S j x ∧ S j y ∧ S j t ∧ S j u ∧ S j a ∧ S j b := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,cover,steps⟩ := hist
  have old := (steps n).1
  have more := Release.insert b (Release.insert a (Release.insert u (Release.insert t
    (Release.insert y (Release.insert x (Release.insert d (Release.insert o (Release.insert e old))))))))
  obtain ⟨m,keep⟩ := cover _ more
  refine ⟨m+(n+1),Nat.le_add_left (n+1) m,?_⟩
  intro j late
  have all := keep j (Nat.le_trans (Nat.le_add_right m (n+1)) late)
  exact ⟨fun z sz => all z (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl sz))))))))),
    all e (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr rfl))))))))),
    all o (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr rfl)))))))),
    all d (.inl (.inl (.inl (.inl (.inl (.inl (.inr rfl))))))),
    all x (.inl (.inl (.inl (.inl (.inl (.inr rfl)))))),
    all y (.inl (.inl (.inl (.inl (.inr rfl))))),
    all t (.inl (.inl (.inl (.inr rfl)))),
    all u (.inl (.inl (.inr rfl))),all a (.inl (.inr rfl)),all b (.inr rfl)⟩


/-- At every finite stage one later transition has six previously absent
    rows. Both cells and the whole old state are eventually present together. -/
theorem trs_schedule {S : Nat → X → Prop} (w : rw_marked (Links K) e o f M D P)
    (read : Concise.ContactInput.readings (Links K) e K L) (hist : cu_history K L e g o S)
    (ee : IntrinsicSum (Links K) e e d) (seed : trq_orbit (Links K) e o d p) (n : Nat) :
    ∃ x y t u a b, trq_orbit (Links K) e o d x ∧ trq_move (Links K) e o d x y ∧
      IntrinsicSum (Links K) e t y ∧ IntrinsicSum (Links K) u t o ∧ K t e a ∧ L u e b ∧
      ro_less (Links K) e o p x ∧
      (∀ z, S n z → ¬ SameRow (Links K) x z ∧ ¬ SameRow (Links K) y z ∧
        ¬ SameRow (Links K) t z ∧ ¬ SameRow (Links K) u z ∧
        ¬ SameRow (Links K) a z ∧ ¬ SameRow (Links K) b z) ∧
      ∃ m, n < m ∧ ∀ j, m ≤ j → (∀ z, S n z → S j z) ∧
        S j e ∧ S j o ∧ S j d ∧ S j x ∧ S j y ∧ S j t ∧ S j u ∧ S j a ∧ S j b := by
  have batch : Batch (S n) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,steps⟩ := hist
    exact (steps n).1
  obtain ⟨x,y,t,u,a,b,hx,⟨xy,et,ut,ka,lb⟩,lt,fresh⟩ := trs_fresh w read ee batch seed
  exact ⟨x,y,t,u,a,b,hx,xy,et,ut,ka,lb,lt,fresh,trs_collect hist n d x y t u a b⟩

#print axioms trs_fresh
#print axioms trs_collect
#print axioms trs_schedule
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
