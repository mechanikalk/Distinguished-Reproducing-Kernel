import OrbitImage
import OrbitApart
import OrbitZero
import OrbitCoverage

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

namespace OrbitTest
open SymmetryTest
open RankTest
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


theorem ball_axis (rx : Radial Q e x) (h : Flow.Ball Q e x y a) : Radial Q e y := by
  rcases h with rfl|⟨_,_,_,_,minus,_⟩
  · exact rx
  exact minus.1

theorem input_sample (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (t : U=Entries F o ∨ RankTest.Readout F e o U) :
    ∃ x, Radial (Links (Entries F)) e x ∧ U o x := by
  rcases t with rfl|t
  · exact ⟨e,.inl rfl,first_row F r o⟩
  have d := r.source.diagonal.tests
  obtain ⟨x,rx,v,_⟩ := finite_fit d ((trace_iff d).mp ((readout_iff F r).mp t)) (.zero r.spine.origin)
  exact ⟨x,rx,v⟩

/- One actual sample forces one axial preimage. Since both sides of
   the motion preserve incidence, the remaining preimages agree. -/
theorem consistent (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (t : U=Entries F o ∨ RankTest.Readout F e o U)
    (g : LinkedPair (Entries F) M N) :
    Image (Links (Entries F)) e U M y ↔
      ∃ x, Radial (Links (Entries F)) e x ∧ M x y ∧ Intersects (Links (Entries F)) e U x := by
  constructor
  · intro h
    obtain ⟨x,m,w⟩ := h o (.zero r.spine.origin)
    obtain ⟨u,ru,b⟩ := input_sample F r t
    obtain ⟨_,_,_,a,c⟩ := w u b
    have rx := ball_axis (ball_axis ru a) c
    exact ⟨x,rx,m,(image_iff r.spine g rx m).mp h⟩
  rintro ⟨x,_,m,z⟩
  exact image_of z m

theorem seed_of_lift (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (h : Lift F e o) : CentreRoots (Entries F) := by
  obtain ⟨_,V,v,_⟩ := h _ (.inl rfl) _ _ (unit_motion _)
  exact roots_trace r ((readout_iff F r).mp v)

theorem active_of_lift (F : X → X → X) (h : Lift F e o)
    (t : RankTest.Readout F e o U) : ∃ x, Intersects (Links (Entries F)) e U x := by
  obtain ⟨⟨x,w⟩,_⟩ := h _ (.inr t) _ _ (unit_motion _)
  exact ⟨x,identity_image.mp w⟩

/- A restriction to just the origin row and one readout meeting the
   origin. Both reports may be chosen afresh for each motion. -/
def TwoRows (F : X → X → X) (e o : X) :=
  let K := Entries F
  ∃ U, RankTest.Readout F e o U ∧ Image (Links K) e U Eq o ∧
    ∀ M N, LinkedPair K M N → Reports F e o (K o) M ∧ Reports F e o U M

theorem lift_two (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (h : Lift F e o) : TwoRows F e o := by
  obtain ⟨U,t,z⟩ := zero_trace r (seed_of_lift F r h)
  have u := (readout_iff F r).mpr t
  exact ⟨_,u,identity_image.mpr z,fun M N g =>
    ⟨(h _ (.inl rfl) M N g).2,(h _ (.inr u) M N g).2⟩⟩

theorem two_separate (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (h : TwoRows F e o) : GermInvariant (Entries F) e o := by
  have p := r.spine
  have d := r.source.diagonal.tests
  obtain ⟨U,u,img,rep⟩ := h
  have z := identity_image.mp img
  have run := (axis_run d).mp ((trace_iff d).mp ((readout_iff F r).mp u))
  apply (germ_iff r).mpr
  apply Escape.source_one d run z
  intro x m
  have rx := Escape.run_radial d run m
  rcases (datum_axis_orbit r.datum).1 _ ((p.aligned_axis _).mpr rx) with eq|ex
  · exact eq
  obtain ⟨M,N,g,xe⟩ := pair_back ex
  obtain ⟨V,v,all⟩ := (rep M N g).2
  obtain ⟨a,eq|oa,img⟩ := all o (image_of z (g.fixes p.origin p.pin))
  · subst a
    obtain ⟨b,link,live⟩ := all e (image_of m xe)
    exact (origin_apart r ((readout_iff F r).mp v) (identity_image.mp img)
      (identity_image.mp live) (link.imp Eq.symm (zero_cell F r e b).mp)).elim
  exact (p.origin a ((zero_cell F r o a).mp oa)).elim

theorem two_see (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (h : TwoRows F e o) (rx : Radial (Links (Entries F)) e x)
    (nx : ¬ Origin (Links (Entries F)) x) : MotionTest.Seen (Links (Entries F)) e x := by
  have p := r.spine
  have d := r.source.diagonal.tests
  obtain ⟨M,N,g,ex⟩ := ((datum_axis_orbit r.datum).1 _ ((p.aligned_axis _).mpr rx)).resolve_left
    (fun eq => nx (eq.symm ▸ p.origin))
  obtain ⟨_,_,_,rep⟩ := h
  obtain ⟨_,v,all⟩ := (rep M N g).1
  have t := (readout_iff F r).mp v
  obtain ⟨a,link,w⟩ := all _ (image_of (first_image F r) ex)
  have hit := identity_image.mp w
  obtain ⟨y,ry,tag⟩ := Marks.total d rx
  have edge := tag.resolve_right (fun q => nx q.1)
  apply (seen_zero_shift d rx ry edge).mpr
  refine ⟨_,t,?_⟩
  rcases link with rfl|xa
  · exact .inl hit
  have ra := Escape.run_radial d ((axis_run d).mp ((trace_iff d).mp t)) hit
  have eq := Marks.unique d rx ra ry (.inl ((zero_cell F r _ _).mp xa)) tag
  exact .inr (eq ▸ hit)

theorem two_cover (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (h : TwoRows F e o) : PreservesRows F e o := by
  refine (rows_iff_range F r).mpr ⟨two_separate F r h,(MotionTest.range_iff r).mpr ?_⟩
  exact (MotionTest.orbit_iff r).mpr ((MotionTest.seen_iff r.source.diagonal.tests).mp
    (fun _ => two_see F r h))

#print axioms ball_axis
#print axioms input_sample
#print axioms consistent
#print axioms seed_of_lift
#print axioms active_of_lift
#print axioms TwoRows
#print axioms lift_two
#print axioms two_separate
#print axioms two_see
#print axioms two_cover
end OrbitTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
