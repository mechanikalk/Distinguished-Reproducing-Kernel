import ReturnSignedDirect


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

/-- A bound on a potentially successful finite search suffices when
    each individual trial is decidable in Prop. -/
theorem sd_markov (search : pm_monotone_search) (P : Nat → Prop)
    (dec : ∀ n, P n ∨ ¬ P n) (nn : ¬ ¬ (∃ n, P n)) : ∃ n, P n := by
  obtain ⟨n,hit⟩ := pm_search_iff.mp search P nn
  rcases lim_logic_search P dec (n+1) with miss|⟨i,_,pi,_⟩
  · exact False.elim (hit (fun ⟨i,le,pi⟩ => miss i (Nat.lt_succ_of_le le) pi))
  exact ⟨i,pi⟩

/-- Weak excluded middle decides each stable trial. Conversely it
    separates universal failure from the possibility of success. -/
theorem sd_wem_lpo :
    ((∀ P : Prop, ¬ P ∨ ¬ ¬ P) ∧ pm_monotone_search) ↔
    ((∀ P : Prop, ¬ P ∨ ¬ ¬ P) ∧ hr_lpo) := by
  constructor
  · rintro ⟨wem,search⟩
    refine ⟨wem,?_⟩
    intro P dec
    rcases wem (∃ n, P n) with no|nn
    · exact .inl (fun n pn => no ⟨n,pn⟩)
    exact .inr (sd_markov search P dec nn)
  rintro ⟨wem,lp⟩
  refine ⟨wem,?_⟩
  intro P _ stable nn
  have dec (n : Nat) : P n ∨ ¬ P n :=
    (wem (P n)).elim Or.inr (fun yes => .inl (stable n yes))
  exact (lp P dec).resolve_left (fun no => nn (fun ⟨i,pi⟩ => no i pi))

/-- The two logical conditions characterize simultaneous local
    representation and radial uniqueness on a returning solution. -/
theorem sd_local_unique (h : rf_solution Q e K L) (t : rv_return K) :
    (pm_local K e ∧ Range.Unique K) ↔
    ((∀ P : Prop, ¬ P ∨ ¬ ¬ P) ∧ pm_monotone_search) := by
  apply Iff.trans _ sd_wem_lpo.symm
  exact and_congr ((sd_local_iff h).trans ⟨And.right,fun wem => ⟨t,wem⟩⟩)
    (rv_radial_cost h t)

/-- On the same returning solution, radial uniqueness alone is
    equivalent to Markov's principle for decidable trials. The
    nested halving law supplies the weak omniscience step. -/
theorem sd_unique_markov (h : rf_solution Q e K L) (t : rv_return K) :
    Range.Unique K ↔
    ∀ P : Nat → Prop, (∀ n, P n ∨ ¬ P n) → ¬ ¬ (∃ n, P n) → ∃ n, P n := by
  apply Iff.trans (rv_radial_cost h t)
  constructor
  · intro lp P dec nn
    exact (lp P dec).resolve_left (fun no => nn (fun ⟨i,pi⟩ => no i pi))
  intro mp P dec
  obtain ⟨_,_,_,_,_,u⟩ := cx_source h
  have wl := dy_logic u.2.1 ((dy_chain_iff u.1 u.2.1).mp ((rv_frame h u).mp t))
  rcases wl P dec with no|nn
  · exact .inl no
  exact .inr (mp P dec (fun miss => nn (fun i pi => miss ⟨i,pi⟩)))

/-- Monotone search and bounded-history representation suffice for
    uniqueness even without representing all local cuts. -/
theorem sd_search_unique (h : rf_solution Q e K L) (t : rv_return K)
    (search : pm_monotone_search) : Range.Unique K :=
  (sd_unique_markov h t).mpr (sd_markov search)

#print axioms sd_markov
#print axioms sd_wem_lpo
#print axioms sd_local_unique
#print axioms sd_unique_markov
#print axioms sd_search_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
