import MotionFresh
import MotionContact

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


/- A change of offset cannot make two charts fail simultaneously. -/
def Regular (K : X → X → X → Prop) (e : X) (U : X → X → Prop) :=
  ∀ c t, Radial (Links K) e c → Radial (Links K) e t → c≠t →
    Returns K e U c ∨ Returns K e U t

theorem regular_hit (r : ReturnsAt K e f o) (reg : Regular K e U) :
    ∃ z, Intersects (Links K) e U z := by
  have p := r.spine
  have pull {c} (g : Returns K e U c) : ∃ z, Intersects (Links K) e U z := by
    obtain ⟨a,h⟩ := g.1.1 e
    obtain ⟨z,_,v⟩ := (survives_unit r h).2
    exact ⟨z,v⟩
  exact (reg e o (.inl rfl) (zero_axis p.origin) (fun h => p.unit (h.symm ▸ p.origin))).elim pull pull

theorem regular_unique (r : ReturnsAt K e f o) (run : AxisRun (Links K) e U)
    (reg : Regular K e U) (hx : Intersects (Links K) e U x)
    (hy : Intersects (Links K) e U y) : x=y := by
  have d := r.source.diagonal.tests
  have p := d.1.geometry.spine
  have ops := Seed.moves p.incidence p.moves
  have plus := p.incidence.projective_plus p.moves
  have s := (axis_run d).mp run
  have rx := Escape.run_radial d s hx
  have ry := Escape.run_radial d s hy
  have good {c a b} (g : Returns K e U c)
      (sx : Projective.plus (Links K) e c x a) (sy : Projective.plus (Links K) e c y b)
      (na : ¬ Origin (Links K) a) (nb : ¬ Origin (Links K) b) : x=y := by
    obtain ⟨_,_,l,m⟩ := shift_pair r sx na
    obtain ⟨_,_,l',m'⟩ := shift_pair r sy nb
    have ga := (keep_pair l m sx hx).1 _ _ m
    have gb := (keep_pair l' m' sy hy).1 _ _ m'
    obtain rfl := pin_left p g g p.unit ga ga ga gb
    exact ops.cancel p.origin ((plus _ _ _).mp sx) ((plus _ _ _).mp sy)
  obtain ⟨c,a,b,rc,sx,sy,na,nb⟩ := shared_shift r rx ry
  obtain ⟨i,si⟩ := ops.solve p.origin rx (zero_axis p.origin)
  obtain ⟨j,sj⟩ := ops.solve p.origin ry (zero_axis p.origin)
  obtain ⟨t,rt,ti,tj,tc⟩ := phase_fresh d run ((plus _ _ _).mpr si).2.1 ((plus _ _ _).mpr sj).2.1 rc
  rcases reg c t rc rt (Ne.symm tc) with g|g
  · exact good g sx sy na nb
  obtain ⟨u,tu⟩ := ops.sum_exists p.origin rt rx
  obtain ⟨v,tv⟩ := ops.sum_exists p.origin rt ry
  refine good g ((plus _ _ _).mpr tu) ((plus _ _ _).mpr tv) ?_ ?_
  · intro hu
    obtain rfl := p.pin hu
    exact ti (ops.cancel p.origin (ops.commute p.origin tu) si)
  intro hv
  obtain rfl := p.pin hv
  exact tj (ops.cancel p.origin (ops.commute p.origin tv) sj)

theorem regular_iff (r : ReturnsAt K e f o) (run : AxisRun (Links K) e U) :
    Regular K e U ↔ ∃ z, Intersects (Links K) e U z ∧
      ∀ t, Intersects (Links K) e U t → t=z := by
  have p := r.spine
  have d := r.source.diagonal.tests
  have ops := Seed.moves p.incidence p.moves
  have plus := p.incidence.projective_plus p.moves
  constructor
  · intro reg
    obtain ⟨z,h⟩ := regular_hit r reg
    exact ⟨z,h,fun _ k => regular_unique r run reg k h⟩
  rintro ⟨z,hit,only⟩ c t rc rt ct
  have rz := Escape.run_radial d ((axis_run d).mp run) hit
  have return_at {s a} (ha : Plus (Links K) e f s z a) (nz : ¬Origin (Links K) a) :
      Returns K e U s := by
    have sh := (plus _ _ _).mpr ha
    obtain ⟨_,_,g,me⟩ := shift_pair r sh nz
    exact recombine r g me sh hit only
  obtain ⟨a,ca⟩ := ops.sum_exists p.origin rc rz
  obtain ⟨b,tb⟩ := ops.sum_exists p.origin rt rz
  rcases p.split ca.1 with za|na
  · refine .inr (return_at tb ?_)
    intro zb
    obtain rfl := p.pin za
    obtain rfl := p.pin zb
    exact ct (ops.cancel p.origin (ops.commute p.origin ca) (ops.commute p.origin tb))
  exact .inl (return_at ca na)

#print axioms Regular
#print axioms regular_hit
#print axioms regular_unique
#print axioms regular_iff
end MotionTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
