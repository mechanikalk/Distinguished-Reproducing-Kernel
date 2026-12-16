import ReturnReflexExamples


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

variable {U V G H : X → X → Prop}

/-- Reversing a pair uses only its two onto clauses. -/
theorem tn_back (m : sc_pair Q M N) : sc_pair Q (Reverse M) (Reverse N) :=
  ⟨⟨m.1.2.1,m.1.1,fun h k => (m.1.2.2 h k).symm⟩,
    ⟨m.2.1.2.1,m.2.1.1,fun h k => (m.2.1.2.2 h k).symm⟩,
    fun a b => (m.2.2 a b).symm⟩

theorem tn_ray (m : sc_pair Q M N) (xi : M x i) (r : Radial Q k i) :
    Aligned Q k x :=
  (m.1.2.2 xi k).mpr ⟨i,r,fun _ => Iff.rfl⟩

theorem tn_silent (sym : ∀ x y, Q x y → Q y x) (m : sc_pair Q M N) (xi : M x i)
    (s : sx_quiet Q k x) : sx_quiet Q k i := by
  intro t rt hit
  obtain ⟨a,at'⟩ := m.2.1.2.1 t
  obtain ⟨b,rb,row⟩ := tn_ray (sc_swap sym m) at' rt
  exact s b rb (sym _ _ ((row x).mpr (sym _ _ ((m.2.2 xi at').mpr hit))))

theorem tn_same (sym : ∀ x y, Q x y → Q y x) (m : sc_pair Q M N) (xi : M x i)
    (uj : M u j) (s : Same Q k x u) : Same Q k i j := by
  intro t rt
  obtain ⟨a,at'⟩ := m.2.1.2.1 t
  obtain ⟨b,rb,row⟩ := tn_ray (sc_swap sym m) at' rt
  have move (z : X) : Q z b ↔ Q z a :=
    ⟨fun h => sym _ _ ((row z).mp (sym _ _ h)),fun h => sym _ _ ((row z).mpr (sym _ _ h))⟩
  exact (m.2.2 xi at').symm.trans
    ((move x).symm.trans ((s b rb).trans ((move u).trans (m.2.2 uj at'))))

theorem tn_flat (sym : ∀ x y, Q x y → Q y x) (m : sc_pair Q M N) (xi : M x i) :
    ev_step Q i x x :=
  fun _ q t rt => ⟨fun hit => False.elim (tn_silent sym m xi q t rt hit),
    fun hit => False.elim (q t rt hit)⟩

/-- Applying just the first member of a paired motion to the first
    position respects the comparison, even before a plane is recovered. -/
theorem tn_action (sym : ∀ x y, Q x y → Q y x) (m : sc_pair Q M N) (xi : M x i)
    (uj : M u j) (s : ev_link Q x y u v) : ev_link Q i y j v := by
  intro B p hit
  let C := fun a b => ∃ c, M a c ∧ B c b
  have test : ev_test Q C := by
    refine ⟨?_,?_,?_⟩
    · rintro a b c step ⟨r,ar,z⟩
      obtain ⟨t,ct⟩ := m.1.1 c
      exact ⟨t,ct,p.1 r b t (fun k q => tn_same sym m ar ct (step k q)) z⟩
    · rintro a b c step ⟨r,ar,z⟩
      exact ⟨r,ar,p.2.1 r b c (fun k q => step k (tn_silent sym (tn_back m) ar q)) z⟩
    rintro a b ⟨r,ar,z⟩
    obtain ⟨t,bt⟩ := m.1.1 b
    exact ⟨t,bt,p.1 b b t (ev_back (tn_flat sym m bt))
      (p.2.2 a b (p.1 r a a (tn_flat sym m ar) z))⟩
  obtain ⟨r,ur,z⟩ := s C test ⟨i,xi,hit⟩
  exact ev_rows (sc_row m ur uj) (show SameRow Q v v from fun _ => Iff.rfl) B p z

#print axioms tn_back
#print axioms tn_ray
#print axioms tn_silent
#print axioms tn_same
#print axioms tn_flat
#print axioms tn_action
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
