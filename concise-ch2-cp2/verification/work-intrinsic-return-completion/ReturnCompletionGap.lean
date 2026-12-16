import ReturnCompletionSchedule
import ReturnCompletionTable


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

/-- An exhaustive sequence supplies a specific nonempty, bounded
    predicate of realized readings with no supremum. Its members are
    the left endpoints of the deterministic finite refinements. -/
theorem lub_gap (h : rf_law Q e o) (s : Start Q e f o)
    (S : Nat → X → Prop) (fin : ∀ n, Batch (S n)) (all : ∀ x, ∃ n, S n x) :
    ∃ U, U o ∧ (∀ z, U z → ∃ x, Projective.quadrance Q e true o x z) ∧
      ¬ ∃ a, lub_upper Q e f U a ∧ ∀ b, lub_upper Q e f U b → NormBelow Q e f a b := by
  let B := fun n z => ∃ x, S n x ∧ Projective.quadrance Q e true o x z
  have fixed : ∀ n z, B n z → Adjoint Q e f z z := by
    rintro _ _ ⟨_,_,_,g⟩
    exact (lub_rad_bounds s g).1
  have p := s.1.spine
  obtain ⟨a,fa,oa,ae⟩ := lub_nest_half s
  obtain ⟨U,uo,up,lo,avoid⟩ := lub_nest_cut s B (fun n => lub_avoid Q e f o (B n))
    (fun n _ _ ax ay xy => lub_avoid_step h s (lub_rad_batch s (fin n)) (fixed n) ax ay xy)
    (adjoint_zero p) fa oa
  refine ⟨U,uo,?_,?_⟩
  · intro z uz
    exact (lub_radial s).mpr ⟨(lo z uz).1,(lo z uz).2,
      norm_strict_right p s.from_contact (up.2 z uz) ae⟩
  rintro ⟨z,bound,least⟩
  obtain ⟨x,read⟩ := (lub_radial s).mpr
    ⟨bound.1,bound.2 o uo,norm_strict_right p s.from_contact (least a up) ae⟩
  obtain ⟨n,sx⟩ := all x
  exact lub_nest_exclude avoid bound least n ⟨x,sx,read⟩

/-- For actual tables, a single realized quadrance escapes the schedule
    on both sides. No monotonicity or distinctness of names is needed. -/
theorem lub_escape (h : rf_solution Q e K L) (c : lub_table K e)
    (S : Nat → X → Prop) (fin : ∀ n, Batch (S n)) :
    ∃ o x z, Origin (Links K) o ∧ ReadQ K o x z ∧ ReadQ L o x z ∧
      ∀ n y, S n y → ¬ ReadQ K o y z ∧ ¬ ReadQ L o y z := by
  obtain ⟨_,_,_,_,O,w⟩ := cx_source h
  obtain ⟨_,d,_,_,_,_,_,m,_⟩ := gp_frame_readings h w
  obtain ⟨o,a⟩ := d.right O
  obtain ⟨z,⟨x,r⟩,miss⟩ := lub_bridge_missed w.1 w.2.1 ((lub_frame h w).mp c) d a m S fin
  obtain ⟨_,_,_,_,same,_⟩ := rf_again h
  exact ⟨o,x,z,(d.origin a).mpr w.2.1.1.spine.origin,r,(same _ _ _).mpr r,fun n y b =>
    ⟨miss n y b,fun l => miss n y b ((same _ _ _).mp l)⟩⟩

theorem lub_uncovered (h : rf_solution Q e K L) (c : lub_table K e)
    (S : Nat → X → Prop) (fin : ∀ n, Batch (S n)) :
    ∃ x, ∀ n, ¬ S n x := by
  obtain ⟨_,x,_,_,k,_,miss⟩ := lub_escape h c S fin
  exact ⟨x,fun n b => (miss n x b).1 k⟩

#print axioms lub_gap
#print axioms lub_escape
#print axioms lub_uncovered
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
