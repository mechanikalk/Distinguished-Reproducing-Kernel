import ReturnPolarityChoice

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


variable {Y : Type} {R : Y → Y → Prop} {G : X → Y → Prop}

/-- The input is one binary relation. Both the marks and the trial
    motion are existential. No polarity test is part of admission. -/
def po_datum (Q : X → X → Prop) := ∃ e o M, gr_base Q e o M

/-- The second incidence is read from the first using a silent row. -/
def po_other (Q : X → X → Prop) (x y : X) :=
  ∃ o, Origin Q o ∧ po_flip Q o x y

/-- The compact incidence is the member opposite a witnessed loop.
    This rule uses only positive witnesses for which side to read. -/
def po_core (Q : X → X → Prop) (x y : X) :=
  (Q x y ∧ ∃ t, po_other Q t t) ∨ (po_other Q x y ∧ ∃ t, Q t t)

theorem po_at (g : gr_base Q e o M) : Equivalent (po_other Q) (po_flip Q o) := by
  intro x y
  constructor
  · rintro ⟨a,z,h⟩
    exact ((uf_classify g a).1.mp z) ▸ h
  exact fun h => ⟨o,(gr_origin g).1,h⟩

theorem po_other_map (d : Bridge Q R G) : Bridge (po_other Q) (po_other R) G := by
  refine ⟨d.left,d.right,?_⟩
  intro x y u v dx dy
  exact ir_carry_exists d fun dz => and_congr (d.origin dz) ((po_carry d dz).edge dx dy)

theorem po_core_map (d : Bridge Q R G) : Bridge (po_core Q) (po_core R) G := by
  have k := po_other_map d
  refine ⟨d.left,d.right,?_⟩
  intro x y u v dx dy
  exact or_congr (and_congr (d.edge dx dy) (ir_carry_exists d fun h => k.edge h h))
    (and_congr (k.edge dx dy) (ir_carry_exists d fun h => d.edge h h))

theorem po_other_eq {T : X → X → Prop} (q : Equivalent Q T) :
    Equivalent (po_other Q) (po_other T) := by
  intro x y
  exact exists_congr fun z => and_congr (q.origin z) (exists_congr fun u =>
    and_congr (q.sum y u z) (q x u))

theorem po_core_eq {T : X → X → Prop} (q : Equivalent Q T) :
    Equivalent (po_core Q) (po_core T) := by
  have r := po_other_eq q
  intro x y
  exact or_congr (and_congr (q x y) (exists_congr fun t => r t t))
    (and_congr (r x y) (exists_congr fun t => q t t))

theorem po_reverse (g : po_datum Q) : Equivalent (po_other (po_other Q)) Q := by
  obtain ⟨_,_,_,b⟩ := g
  intro x y
  exact (po_other_eq (po_at b) x y).trans
    ((po_at (po_base b) x y).trans (po_twice b x y))

theorem po_unordered (g : po_datum Q) : Equivalent (po_core (po_other Q)) (po_core Q) := by
  have r := po_reverse g
  intro x y
  exact (or_congr (and_congr Iff.rfl (exists_congr fun t => r t t))
    (and_congr (r x y) Iff.rfl)).trans ⟨Or.symm,Or.symm⟩

theorem po_clean (ok : uf_datum Q) : Equivalent (po_core Q) Q := by
  obtain ⟨e,o,M,h⟩ := uf_return.mp ok
  have k := (po_at h.1 e e).mpr ((po_calibrated h.1).mp h)
  intro x y
  exact ⟨fun t => (t.resolve_right fun ⟨_,z,w⟩ => ok.2 z w).1,
    fun t => .inl ⟨t,e,k⟩⟩

theorem po_dirty (g : gr_base Q e o M) (hit : ∃ a, Q a a) :
    Equivalent (po_core Q) (po_flip Q o) := by
  have h := ((po_exact g).2.1.mpr hit).2
  intro x y
  exact ⟨fun t => (po_at g x y).mp (t.resolve_left
    fun ⟨_,z,w⟩ => h _ ((po_at g z z).mp w)).1,fun t => .inr ⟨(po_at g x y).mpr t,hit⟩⟩

#print axioms po_datum
#print axioms po_other
#print axioms po_core
#print axioms po_at
#print axioms po_other_map
#print axioms po_core_map
#print axioms po_other_eq
#print axioms po_core_eq
#print axioms po_reverse
#print axioms po_unordered
#print axioms po_clean
#print axioms po_dirty
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
