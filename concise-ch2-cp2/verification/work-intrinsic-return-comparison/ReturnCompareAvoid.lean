import ReturnCompareSup
import ReturnCompareBatch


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

/-- A failure is witnessed by a particular comparison at each point.
    The first alternative is a missed lower test. The second gives
    a smaller upper bound. -/
def rv_misses (K : X → X → X → Prop) (U : X → Prop) (x : X) :=
  (∃ y, U y ∧ ¬ Range.Precedes K y x) ∨ (∃ y, rv_top K U y ∧ ¬ Range.Precedes K x y)

def rv_gap (K : X → X → X → Prop) (e : X) :=
  ∃ S, rv_growth K S ∧ rv_top K (rv_seen K S) e ∧
    rv_finite K (rv_seen K S) (rv_top K (rv_seen K S)) ∧
    ∀ x, rv_misses K (rv_seen K S) x

theorem rv_gap_reject (r : ReturnsAt K e f o) (gap : rv_gap K e) :
    ¬ rv_return K ∧ ¬ rv_closed K ∧ ¬ rv_fill K := by
  obtain ⟨S,grow,bound,fin,miss⟩ := gap
  have no : ¬ ∃ x, rv_answer K (rv_seen K S) (rv_top K (rv_seen K S)) x := by
    rintro ⟨x,low,up⟩
    rcases miss x with ⟨y,hy,bad⟩|⟨y,hy,bad⟩
    · exact bad (low y hy)
    exact bad (up y hy)
  have bad : ¬ rv_reply K (rv_seen K S) := by
    rintro ⟨x,test⟩
    exact no ⟨x,(test x).mp (Range.reflexive r x),fun y => (test y).mpr⟩
  exact ⟨fun t => bad (t S grow ⟨e,bound⟩),fun c => bad (c _ ⟨e,bound⟩),
    fun fill => no (fill _ _ ⟨e,bound⟩ fin)⟩

/-- Diagonalization over the radii in finite states needs neither a
    listing of the field nor a choice of square roots. -/
theorem rv_avoid (h : rf_law (Links K) e o) (s : Start (Links K) e f o)
    (S : Nat → X → Prop) (fin : ∀ n, Batch (S n)) :
    ∃ A : Nat → X → Prop, lim_sequence A ∧
      (∀ n t, A n t → ∃ x, Projective.quadrance (Links K) e true o x t) ∧
      (∀ n t u, A n t → A (n+1) u → NormLess (Links K) e t u) ∧
      ∀ n x a, S n x → Projective.pairing (Links K) e x x a →
        (∃ u, A (n+1) u ∧ NormLess (Links K) e a u) ∨
        ∃ v, lub_upper (Links K) e f (fun z => ∃ n, A n z) v ∧ NormLess (Links K) e v a := by
  let B := fun n a => ∃ x, S n x ∧ Projective.pairing (Links K) e x x a
  have batch (n) : Batch (B n) := by
    apply lub_rad_send (fun x a => Projective.pairing (Links K) e x x a) (fin n)
    intro x
    obtain ⟨a,_,xx,only⟩ := pair_value s.1.spine x x
    exact ⟨a,xx,only⟩
  have fixed : ∀ n a, B n a → Adjoint (Links K) e f a a := by
    rintro _ _ ⟨_,_,xx⟩
    exact rv_fixed s xx
  obtain ⟨A,i,m,d,side,_⟩ := lim_avoid h s B batch fixed
  exact ⟨A,i,m,d,fun n x a sx xx => side n a ⟨x,sx,xx⟩⟩

#print axioms rv_misses
#print axioms rv_gap
#print axioms rv_gap_reject
#print axioms rv_avoid
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
