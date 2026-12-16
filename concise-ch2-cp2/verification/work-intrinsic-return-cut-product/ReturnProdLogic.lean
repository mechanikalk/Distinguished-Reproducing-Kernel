import ReturnProdWitness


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

variable {V W Z : X → Prop}

/-- Close the two possible readings zero and one. The first reading
    is always present, and a proof of P supplies the second. -/
theorem pm_binary_pos (s : Start Q e f o) (P : Prop) :
    mc_pos Q e f o (mc_hull Q e f (lub_binary o e P)) := by
  have p := s.1.spine
  have origin : lub_binary o e P o := .inl rfl
  refine ⟨mc_close s ?_ ⟨o,origin⟩
    ⟨e,lub_binary_bound s (adjoint_unit p) (lub_unit_positive s) P⟩,
    mc_in (adjoint_zero p) origin⟩
  rintro _ (rfl|⟨rfl,_⟩)
  · exact adjoint_zero p
  exact adjoint_unit p

theorem pm_binary_zero (s : Start Q e f o) (P : Prop) :
    (∀ x, mc_hull Q e f (lub_binary o e P) x ↔ mc_point Q e f o x) ↔ ¬ P := by
  have p := s.1.spine
  constructor
  · intro zero yes
    exact lub_absurd s (lub_unit_positive s)
      ((zero e).mp (mc_in (adjoint_unit p) (.inr ⟨rfl,yes⟩)))
  intro no x
  have u := pm_binary_pos s P
  refine ⟨fun hx => hx.2 o ⟨adjoint_zero p,?_⟩,mc_down s u.1 u.2⟩
  rintro _ (rfl|⟨_,yes⟩)
  · exact norm_refl p (adjoint_zero p).1
  exact False.elim (no yes)

/-- Deciding equality to the zero cut has exactly the strength of
    weak excluded middle. Equality here is pointwise agreement. -/
theorem pm_zero_cost (h : rf_law Q e o) (s : Start Q e f o) :
    (∀ U, mc_pos Q e f o U →
      ((∀ x, U x ↔ mc_point Q e f o x) ∨ ¬ (∀ x, U x ↔ mc_point Q e f o x))) ↔
    (∀ P : Prop, ¬ P ∨ ¬ ¬ P) := by
  constructor
  · intro decide P
    rcases decide _ (pm_binary_pos s P) with zero|nonzero
    · exact .inl ((pm_binary_zero s P).mp zero)
    exact .inr (fun no => nonzero ((pm_binary_zero s P).mpr no))
  intro split U u
  rcases split (pm_live Q e o U) with no|some
  · exact .inl ((pm_zero_iff h s u).mpr no)
  exact .inr (fun zero => some ((pm_zero_iff h s u).mp zero))

/-- On the fixed line a cut is an intersection of closed comparisons.
    Each comparison can be recovered from its double negation. -/
theorem pm_member_stable (h : rf_law Q e o) (s : Start Q e f o)
    (u : mc_state Q e f U) (fx : Adjoint Q e f x x) (nn : ¬ ¬ U x) : U x := by
  refine (u.2.2 x).mpr ⟨fx,?_⟩
  intro b top
  exact (lub_cases h s top.1 fx).resolve_left
    (fun bx => nn (fun ux => lub_absurd s bx (top.2 x ux)))

/-- If inclusion in one direction is impossible, downward closure
    and stability force inclusion in the other direction. -/
theorem pm_reverse_sub (h : rf_law Q e o) (s : Start Q e f o)
    (u : mc_state Q e f U) (v : mc_state Q e f V)
    (no : ¬ (∀ x, U x → V x)) : ∀ x, V x → U x := by
  intro x vx
  have fx := mc_fixed v vx
  apply pm_member_stable h s u fx
  intro miss
  apply no
  intro y uy
  rcases lub_total h s (mc_fixed u uy) fx with yx|xy
  · exact mc_down s v vx yx
  exact False.elim (miss (mc_down s u uy xy))

/-- Compare the binary cut with the principal cut at one half. The
    first inclusion rules out P, the reverse rules out its negation. -/
theorem pm_total_cost (h : rf_law Q e o) (s : Start Q e f o) :
    (∀ U V, mc_pos Q e f o U → mc_pos Q e f o V →
      (∀ x, U x → V x) ∨ ∀ x, V x → U x) ↔
    (∀ P : Prop, ¬ P ∨ ¬ ¬ P) := by
  constructor
  · intro total P
    have p := s.1.spine
    obtain ⟨a,fa,oa,ae⟩ := lub_nest_half s
    have half : mc_pos Q e f o (mc_point Q e f a) := ⟨mc_principal s fa,lub_le s oa⟩
    rcases total _ _ (pm_binary_pos s P) half with le|ge
    · exact .inl (fun yes =>
        lub_absurd s ae (le e (mc_in (adjoint_unit p) (.inr ⟨rfl,yes⟩))))
    exact .inr (fun no => lub_absurd s oa
      (((pm_binary_zero s P).mpr no a).mp (ge a (norm_refl p fa.1))))
  intro split U V u v
  rcases split (∀ x, U x → V x) with no|nn
  · exact .inr (pm_reverse_sub h s u.1 v.1 no)
  exact .inl (fun x ux => pm_member_stable h s v.1 (mc_fixed u.1 ux)
    (fun miss => nn (fun sub => miss (sub x ux))))

#print axioms pm_binary_pos
#print axioms pm_binary_zero
#print axioms pm_zero_cost
#print axioms pm_member_stable
#print axioms pm_reverse_sub
#print axioms pm_total_cost
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
