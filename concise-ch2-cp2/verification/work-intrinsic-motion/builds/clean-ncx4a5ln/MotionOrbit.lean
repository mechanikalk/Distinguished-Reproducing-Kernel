import ReflectEntry

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l m j' p q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {k s : X}

namespace MotionTest
open ReflectionTest
open Marks
open Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

/-
A row is observable when a run tracks it or a row tagged by it.
The same data can be read as an observation of a point or its neighbour.
-/
def Seen (Q : X → X → Prop) (e x : X) :=
  ∃ U y, AxisRun Q e U ∧ Marks.Tracks Q e U y ∧ (y=x ∨ Tag Q y x)

def Invariant (K : X → X → X → Prop) (e : X) :=
  ∀ x y, Radial (Links K) e x → Seen (Links K) e x → Partner K x y → Seen (Links K) e y

theorem seen_edge (d : DualTests Q e f o) (rx : Radial Q e x)
    (ry : Radial Q e y) (edge : Q x y) :
    Seen Q e x ↔ ∃ U, AxisRun Q e U ∧ (Marks.Tracks Q e U x ∨ Marks.Tracks Q e U y) := by
  constructor
  · rintro ⟨U,z,run,t,rfl|tag⟩
    · exact ⟨U,run,.inl t⟩
    have eq := Marks.unique d rx t.1 ry (Marks.reverse d tag) (.inl edge)
    exact ⟨U,run,.inr (eq ▸ t)⟩
  rintro ⟨U,run,h|h⟩
  · exact ⟨U,x,run,h,.inl rfl⟩
  exact ⟨U,y,run,h,.inr (Marks.reverse d (.inl edge))⟩

theorem seen_iff (d : DualTests Q e f o) :
    (∀ x, Radial Q e x → ¬ Origin Q x → Seen Q e x) ↔
    ∀ x y, Radial Q e x → Radial Q e y → Q x y →
      ∃ U, AxisRun Q e U ∧ (Marks.Tracks Q e U x ∨ Marks.Tracks Q e U y) := by
  constructor
  · exact fun h x y rx ry xy => (seen_edge d rx ry xy).mp (h x rx (fun z => z y xy))
  intro h x rx nx
  obtain ⟨y,ry,t⟩ := Marks.total d rx
  have edge := t.resolve_right (fun pair => nx pair.1)
  exact (seen_edge d rx ry edge).mpr (h _ _ rx ry edge)

/- Orbit transport acts on the nonzero part of the axis. An incidence
   partner of the isolated origin is itself the origin. -/
theorem orbit_iff (r : ReturnsAt K e f o) :
    (Seen (Links K) e e ∧ Invariant K e) ↔
    ∀ x y, Radial (Links K) e x → Radial (Links K) e y → Links K x y →
      ∃ U, AxisRun (Links K) e U ∧
        (Marks.Tracks (Links K) e U x ∨ Marks.Tracks (Links K) e U y) := by
  have d := r.source.diagonal.tests
  have p := d.1.geometry.spine
  have orbit := datum_axis_orbit r.datum
  apply Iff.trans _ (seen_iff d)
  constructor
  · rintro ⟨atUnit,all⟩ x rx nx
    have ex := (orbit.1 _ ((p.aligned_axis x).mpr rx)).resolve_left
      (fun eq => nx (eq.symm ▸ p.origin))
    exact all e x (.inl rfl) atUnit ex
  intro all
  refine ⟨all e (.inl rfl) p.unit,?_⟩
  intro x y rx obs step
  rcases orbit.1 _ ((p.aligned_axis x).mpr rx) with eq|ex
  · obtain ⟨_,_,motion,h⟩ := step
    have z := (motion.zero h).mp (eq.symm ▸ p.origin)
    have same : x=y := eq.trans (orbit.pin p.unit z).symm
    exact same ▸ obs
  have ey := pair_then ex step
  exact all y ((p.aligned_axis y).mp ey.aligned) (ey.live p.unit)

/- Observable rows distinguish the whole axis constructively. The
   witness is a row which actually gives different answers. -/
theorem seen_separates (d : DualTests Q e f o) :
    (∀ x, Radial Q e x → ¬ Origin Q x → Seen Q e x) ↔
    ∀ x y, Radial Q e x → Radial Q e y → x ≠ y →
      ∃ z, Radial Q e z ∧ Seen Q e z ∧ ((Q z x ∧ ¬ Q z y) ∨ (Q z y ∧ ¬ Q z x)) := by
  have p := d.1.geometry.spine
  have detect (all : ∀ x, Radial Q e x → ¬ Origin Q x → Seen Q e x)
      {x y} (rx : Radial Q e x) (ry : Radial Q e y) (ne : x≠y) (nx : ¬ Origin Q x) :
      ∃ z, Radial Q e z ∧ Seen Q e z ∧ Q z x ∧ ¬ Q z y := by
    obtain ⟨z,rz,t⟩ := Marks.total d rx
    have zx := p.symmetric (t.resolve_right (fun pair => nx pair.1))
    exact ⟨z,rz,all z rz (fun hz => hz _ zx),zx,
      fun zy => ne (Marks.unique d rz rx ry (.inl zx) (.inl zy))⟩
  constructor
  · intro all x y rx ry ne
    rcases p.split rx with zx|nx
    · have ny : ¬ Origin Q y := fun zy => ne ((p.pin zx).trans (p.pin zy).symm)
      obtain ⟨z,rz,h,t⟩ := detect all ry rx (Ne.symm ne) ny
      exact ⟨z,rz,h,.inr t⟩
    obtain ⟨z,rz,h,t⟩ := detect all rx ry ne nx
    exact ⟨z,rz,h,.inl t⟩
  intro sep x rx nx
  obtain ⟨z,rz,obs,edge⟩ := sep x o rx (zero_axis p.origin)
    (fun eq => nx (eq.symm ▸ p.origin))
  have zx := (edge.resolve_right (fun zo => p.origin z (p.symmetric zo.1))).1
  obtain ⟨U,run,h⟩ := (seen_edge d rz rx zx).mp obs
  exact (seen_edge d rx rz (p.symmetric zx)).mpr ⟨U,run,h.symm⟩

#print axioms Seen
#print axioms Invariant
#print axioms seen_edge
#print axioms seen_iff
#print axioms orbit_iff
#print axioms seen_separates
end MotionTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
