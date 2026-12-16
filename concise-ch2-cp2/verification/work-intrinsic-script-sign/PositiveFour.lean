import PositivePoint

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Positive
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
open NativeIncidencePlane (Power)

variable {L : X → X → X → Prop}

/-- Each intermediate mixture either exposes an asymmetric label in the
    original table or satisfies the same norm and equality test. -/
theorem positive_mixture (r : ReturnsAt K e f o) (opp : Plus (Links K) e f e m o)
    (mix : positive_mix K e f L) :
    ∀ a b c d, L o o a → L o e b → L o m c → L e e d →
      (∃ x y i j, K x y i ∧ K y x j ∧ i≠j) ∨ positive_balance (Links K) e f o a b c d := by
  obtain ⟨p,anc,comm,_⟩ := geometry r
  refine mix (fun A => ∀ a b c d, A o o a → A o e b → A o m c → A e e d →
    (∃ x y i j, K x y i ∧ K y x j ∧ i≠j) ∨ positive_balance (Links K) e f o a b c d)
    (fun _ _ _ _ _ => positive_point r opp) ?_ ?_
  · rintro A B ha hb _ _ _ _ ⟨_,_,a,a',sa⟩ ⟨_,_,b,b',sb⟩ ⟨_,_,c,c',sc⟩ ⟨_,_,d,d',sd⟩
    rcases ha _ _ _ _ a b c d with h|f1
    · exact .inl h
    rcases hb _ _ _ _ a' b' c' d' with h|f2
    · exact .inl h
    exact .inr (positive_add p anc f1 f2 sa sb sc sd)
  rintro w A sw ha _ _ _ _ ⟨_,a,sa⟩ ⟨_,b,sb⟩ ⟨_,c,sc⟩ ⟨_,d,sd⟩
  rcases ha _ _ _ _ a b c d with h|f1
  · exact .inl h
  exact .inr (positive_scale p comm f1 sw sa sb sc sd)

/-- Four cells at a common set of weights suffice. Equality of the
    first three makes the discrepancy zero. Equality of the fourth
    with the first is impossible by diagonal growth. -/
theorem positive_asymmetric (r : ReturnsAt K e f o) (test : positive_four K e f o) :
    ∃ x y i j, K x y i ∧ K y x j ∧ i≠j := by
  obtain ⟨_,_,_,opp,mix,a,b,c,d,ee⟩ := test
  rcases positive_mixture r opp mix _ _ _ _ a b c d with h|⟨_,_,_,u,v,s,_,zero⟩
  · exact h
  have p := r.spine
  have op := Seed.moves p.incidence p.moves
  obtain rfl := op.single p.origin u v
  have eq := zero (op.cancel p.origin s (op.plus_zero u.1 p.origin))
  exact (p.unit ((ball_compact_unit r ee).mp eq)).elim

theorem positive_restrict (r : ReturnsAt K e f o) (rep : positive_return K e f) :
    positive_four K e f o := by
  obtain ⟨L,mix,ag⟩ := rep
  have p := r.spine
  obtain ⟨m,opp⟩ := (Seed.moves p.incidence p.moves).solve p.origin (a:=e)
    (.inl rfl) (zero_axis p.origin)
  obtain ⟨d,_,ee,_⟩ := rises r e
  exact ⟨m,L,d,opp,mix,(ag _ _ _).mp (r.1.1 _),(ag _ _ _).mp (r.1.1 _),
    (ag _ _ _).mp (r.1.1 _),(ag _ _ _).mp ee,ee⟩

#print axioms positive_mixture
#print axioms positive_asymmetric
#print axioms positive_restrict
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Positive
