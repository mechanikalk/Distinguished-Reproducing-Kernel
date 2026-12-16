import RankInput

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
variable {Y : Type} {R : Y → Y → Prop} {l j' q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {k s : X}

namespace RankTest
open MotionTest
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


/- The zero cell formed by e and its partner already supplies a seed
   and the sole assignment needed to exclude infinitesimals. -/
theorem anchor_pin (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (s : UnitLaw F e o) : CentreRoots (Entries F) ∧ GermInvariant (Entries F) e o := by
  obtain ⟨_,v,_,rv,_,ve⟩ := r.source.diagonal.tests.1.geometry.anchor
  obtain ⟨_,a,t,_,one⟩ := s.2 v e rv (.inl rfl) ((zero_cell F r v e).mpr ve)
  have run := (readout_iff F r).mp t
  exact ⟨roots_trace r run,pinned_germ r run ((one a).mpr rfl) (fun b => (one b).mp)⟩

theorem transport_seen (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (s : UnitLaw F e o) : MotionTest.Invariant (Entries F) e := by
  have d := r.source.diagonal.tests
  refine And.right ((MotionTest.orbit_iff r).mpr ?_)
  apply (MotionTest.seen_iff d).mp
  intro x rx nx
  obtain ⟨y,ry,t⟩ := Marks.total d rx
  have edge := t.resolve_right (fun p => nx p.1)
  obtain ⟨U,a,h,pair,one⟩ := s.2 x y rx ry ((zero_cell F r x y).mpr edge)
  have live := (one a).mpr rfl
  apply (seen_zero_shift d rx ry edge).mpr
  refine ⟨U,(readout_iff F r).mp h,?_⟩
  rcases pair with rfl|rfl
  · exact .inl ((unit_at r rx nx).mp live)
  exact .inr ((unit_at r ry (fun z => z x (r.spine.symmetric edge))).mp live)

theorem recover (F : X → X → X) (r : ReturnsAt (Entries F) e f o) :
    UnitLaw F e o ↔ MotionTest.Reproduces (Entries F) e o := by
  have d := r.source.diagonal.tests
  constructor
  · intro s
    obtain ⟨roots,germ⟩ := anchor_pin F r s
    refine (remaining r).mpr ⟨roots,germ,transport_seen F r s,?_⟩
    intro U t
    obtain ⟨c,a,h⟩ := s.1 U ((readout_iff F r).mpr t)
    exact ⟨c,e,a,r.spine.unit,.inl h⟩
  intro h
  refine ⟨?_,?_⟩
  · intro U t
    have run := (readout_iff F r).mp t
    obtain ⟨c,a,v,_⟩ := (single_value r run).mp (h.1 _ run)
    exact ⟨c,a,v⟩
  intro x y rx ry z
  have edge := (zero_cell F r x y).mp z
  have nx : ¬ Origin (Links (Entries F)) x := fun g => g y edge
  have ny : ¬ Origin (Links (Entries F)) y := fun g => g x (r.spine.symmetric edge)
  have all := (MotionTest.seen_iff d).mpr ((MotionTest.orbit_iff r).mp ((MotionTest.range_iff r).mp (full_range r h).1))
  obtain ⟨U,t,hit⟩ := (seen_zero_shift d rx ry edge).mp (all _ rx nx)
  have run := (readout_iff F r).mpr t
  rcases hit with u|v
  · exact ⟨U,x,run,.inl rfl,sole_image r h t rx nx u⟩
  exact ⟨U,y,run,.inr rfl,sole_image r h t ry ny v⟩

theorem criterion (F : X → X → X) : Test F e f o ↔ MotionTest.Test F e f o :=
  ⟨fun s => ⟨s.1,(recover F ((ReflectionTest.local_iff F).mp s.1)).mp s.2⟩,
    fun s => ⟨s.1,(recover F ((ReflectionTest.local_iff F).mp s.1)).mpr s.2⟩⟩

#print axioms anchor_pin
#print axioms transport_seen
#print axioms recover
#print axioms criterion
end RankTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
