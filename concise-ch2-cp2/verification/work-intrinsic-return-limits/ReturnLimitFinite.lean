import ReturnLimitBreak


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

/-- Combining finitely many stabilization indices needs no infinite
    choice of points or a decidability test on the entire plane. -/
theorem lim_together {P : Nat → X → Prop} {W : X → Prop}
    (event : ∀ z, W z → ∃ n, ∀ m, n ≤ m → P m z)
    (fin : Batch U) (cap : ∀ z, U z → W z) :
    ∃ n, ∀ m, n ≤ m → ∀ z, U z → P m z := by
  obtain ⟨S,finite,same⟩ := fin
  have r : (∀ z, S z → W z) → ∃ n, ∀ m, n ≤ m → ∀ z, S z → P m z := by
    refine finite (fun A => (∀ z, A z → W z) → ∃ n, ∀ m, n ≤ m → ∀ z, A z → P m z) ?_ ?_
    · exact fun _ => ⟨0,fun _ _ _ no => False.elim no⟩
    intro A a ih ok
    obtain ⟨n,hn⟩ := ih (fun z t => ok z (.inl t))
    obtain ⟨k,hk⟩ := event a (ok a (.inr rfl))
    refine ⟨n+k,?_⟩
    rintro m le z (h|rfl)
    · exact hn m (Nat.le_trans (Nat.le_add_right n k) le) z h
    exact hk m (Nat.le_trans (Nat.le_add_left k n) le)
  obtain ⟨n,hn⟩ := r (fun z a => cap z ((same z).mpr a))
  exact ⟨n,fun m l z b => hn m l z ((same z).mp b)⟩

/-- Every finite list of comparison probes eventually gets exactly its
    final answers from one and the same realized reading, at every later
    stage. No admissible endpoint gets the final answers on all probes. -/
theorem lim_finite (h : rf_law Q e o) (s : Start Q e f o) (A : Nat → X → Prop)
    (fin : ∀ n, Batch (A n)) (all : ∀ x, ∃ n, A n x) :
    ∃ S : Nat → X → Prop, lim_sequence S ∧
      (∀ n z, S n z → ∃ x, Projective.quadrance Q e true o x z) ∧
      (∀ n z w, S n z → S (n+1) w → NormLess Q e z w) ∧
      (∀ U, Batch U → (∀ b, U b → lub_cap Q e o b) →
        ∃ n, ∀ m, n ≤ m → ∀ a, S m a → lim_agrees Q e o S U a) ∧
      ¬ ∃ a, lub_cap Q e o a ∧ lim_agrees Q e o S (fun _ => True) a := by
  obtain ⟨S,i,read,step,settle,no⟩ := lim_break h s A fin all
  refine ⟨S,i,read,step,?_,no⟩
  let P := fun n b => ∀ z, S n z →
    (NormTest Q e z b ↔ ∀ j w, S j w → NormTest Q e w b)
  have event : ∀ b, lub_cap Q e o b → ∃ n, ∀ m, n ≤ m → P m b := by
    rintro b (⟨x,q⟩|⟨eb,_⟩)
    · obtain ⟨k,kx⟩ := all x
      exact ⟨k+1,fun m lt => settle k x b kx q m lt⟩
    have p := s.1.spine
    have test := norm_test p s.from_contact
    have yes : ∀ j w, S j w → NormTest Q e w b := by
      intro j w jw
      have we := lub_le s ((lub_radial s).mp (read j w jw)).2.2
      exact (test w b).mpr (norm_trans p s.from_contact we ((test _ _).mp eb))
    exact ⟨0,fun m _ z hz => ⟨fun _ => yes,fun _ => yes m z hz⟩⟩
  intro U small cap
  obtain ⟨n,update⟩ := lim_together event small cap
  exact ⟨n,fun m le z hz b u _ => update m le b u z hz⟩

#print axioms lim_together
#print axioms lim_finite
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
