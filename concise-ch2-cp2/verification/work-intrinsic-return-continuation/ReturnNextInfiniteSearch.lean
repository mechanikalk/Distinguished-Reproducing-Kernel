import ReturnSymEntry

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

variable {S T : X → Prop}

variable {Y : Type} {I : Y → Prop}

theorem nx_inf_all (h : Batch I) (P : Y → Prop)
    (test : ∀ i, P i ∨ ¬ P i) :
    (∀ i, I i → P i) ∨ ¬ (∀ i, I i → P i) := by
  obtain ⟨U,fu,eq⟩ := h
  have d := fu (fun A => (∀ i, A i → P i) ∨ ¬ (∀ i, A i → P i))
    (.inl (fun _ h => h.elim))
    (fun _ a ih => match ih, test a with
      | .inl g, .inl ha => .inl (fun i h => h.elim (g i) (fun e => e.symm ▸ ha))
      | .inr g, _ => .inr (fun f => g (fun i h => f i (.inl h)))
      | _, .inr ng => .inr (fun f => ng (f _ (.inr rfl))))
  exact d.imp (fun g i h => g i ((eq i).mp h)) (fun g f => g (fun i h => f i ((eq i).mpr h)))

theorem nx_inf_least (P : Nat → Prop) (test : ∀ n, P n ∨ ¬ P n)
    (hit : ∃ n, P n) : ∃ m, P m ∧ ∀ k, P k → m ≤ k := by
  have run (n : Nat) : (∃ m, P m ∧ ∀ k, P k → m ≤ k) ∨ (∀ k, k<n → ¬ P k) := by
    induction n with
    | zero => exact .inr fun k h => (Nat.not_lt_zero k h).elim
    | succ n ih =>
      rcases ih with done|no
      · exact .inl done
      rcases test n with yes|neg
      · exact .inl ⟨n,yes,fun k h => Nat.le_of_not_lt (fun lt => no k lt h)⟩
      refine .inr ?_
      intro k lt h
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with old|eq
      · exact no k old h
      exact neg (eq ▸ h)
  obtain ⟨n,ok⟩ := hit
  exact (run (n+1)).resolve_right (fun no => no n (Nat.lt_succ_self _) ok)

/-- Codes enumerate assignments on finite domains. Every point can
    be supplied separately before assembling the code. -/
def nx_inf_codes (X : Type) (c : Nat → X × X → X) :=
  ∀ I : X × X → Prop, Batch I → ∀ F : X × X → X → Prop,
    (∀ i, I i → ∃ x, F i x) → ∃ n, ∀ i, I i → F i (c n i)

theorem nx_inf_probe (r : ReturnsAt K e f o) (x y u v : X) :
    SameProbes (Links K) x y u v ∨ ¬ SameProbes (Links K) x y u v := by
  obtain ⟨_,_,g,_⟩ := pair_value r.spine x y
  obtain ⟨_,_,h,_⟩ := pair_value r.spine u v
  have eq := probe_equal r.spine g h
  exact (axis_split r.spine g.1 h.1).imp eq.mpr (fun no s => no (eq.mp s))

theorem nx_inf_hit (r : ReturnsAt K e f o) (x y u v : X) :
    let P := ∃ a b, K x y a ∧ K y x b ∧ SameProbes (Links K) u v a b
    P ∨ ¬ P := by
  obtain ⟨a,l⟩ := Escape.table_value r x y
  obtain ⟨b,m⟩ := Escape.table_value r y x
  rcases nx_inf_probe r u v a b with yes|no
  · exact .inl ⟨a,b,l,m,yes⟩
  right
  rintro ⟨_,_,l',m',hit⟩
  obtain rfl := datum_functional r.datum _ _ _ _ l' l
  obtain rfl := datum_functional r.datum _ _ _ _ m' m
  exact no hit

#print axioms nx_inf_all
#print axioms nx_inf_least
#print axioms nx_inf_codes
#print axioms nx_inf_probe
#print axioms nx_inf_hit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
