import ReturnGridTransport
import ReturnOrbitBoth

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000

namespace Concise.FiniteGrid

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Joint Direction Generation Continuity AreaLaw

variable {X : Type} {Q P D : X → X → Prop}
variable {K L : X → X → X → Prop} {e o : X}

theorem column_read (sym : ∀ x y, Q x y → Q y x)
    (p : sc_pair Q D D) (k : Equivalent (ProbeHit Q D) P) :
    test P ↔ test Q := by
  apply columns p.1.1 p.1.2.1
  intro a b ab x
  exact (k x a).symm.trans (rb_hit sym p ab x)

/-- The raw test on the input and on either sign recovers one and
the same answer. Only columns have to change when the sign flips. -/
theorem sides (h : rf_solution Q e K L) :
    (test Q ↔ test (Links K)) ∧ (test Q ↔ test (Links L)) := by
  obtain ⟨_,_,_,o,M,D,N,fr,d,g,k,l,_⟩ := oc_again h
  have a := (column_read fr.1 d k).symm
  have z := co_motion.mp (mt_equivalent.mp (uc_equivalent.mp g))
  have p := po_opposite z.1
  have b : test (Links L) ↔ test (ProbeHit Q D) :=
    column_read z.1.1 p.1 l
  have c : test (ProbeHit Q D) ↔ test Q :=
    column_read fr.1 d (fun _ _ => Iff.rfl)
  exact ⟨a,(b.trans c).symm⟩

/-- Impossibility of a total transfer even if row and column
labels are assigned independently. -/
theorem obstruction {Y : Type} {R : Y → Y → Prop}
    (yes : test Q) (no : ¬ test R) :
    ∀ G H : X → Y → Prop, (∀ a, ∃ b, G a b) → (∀ a, ∃ b, H a b) →
      ¬ (∀ {a b c d}, G a c → H b d → (Q a b ↔ R c d)) :=
  fun _ _ row col eq => no (bipartite row col eq yes)

#print axioms column_read
#print axioms sides
#print axioms obstruction
end Concise.FiniteGrid
