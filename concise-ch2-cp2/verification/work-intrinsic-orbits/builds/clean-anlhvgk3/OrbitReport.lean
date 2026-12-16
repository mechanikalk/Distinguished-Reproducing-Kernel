import OrbitPin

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


theorem report_point (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (s : PreservesRows F e o) (ry : Radial (Links (Entries F)) e y) :
    ∃ V z, RankTest.Readout F e o V ∧ (y=z ∨ F y z=o) ∧
      Image (Links (Entries F)) e V Eq z := by
  have d := r.source.diagonal.tests
  rcases r.spine.split ry with q|n
  · obtain rfl := r.spine.pin q
    obtain ⟨U,t,a⟩ := zero_trace r ((rows_iff_invariant F r).mp s).1
    exact ⟨U,_,(readout_iff F r).mpr t,.inl rfl,identity_image.mpr a⟩
  obtain ⟨x,rx,tag⟩ := Marks.total d ry
  have edge := tag.resolve_right (fun z => n z.1)
  obtain ⟨U,t,h⟩ := (seen_zero_shift d ry rx edge).mp (row_seen F r s y ry n)
  have u := (readout_iff F r).mpr t
  rcases h with a|a
  · exact ⟨_,_,u,.inl rfl,identity_image.mpr a⟩
  exact ⟨_,_,u,.inr ((zero_cell F r _ _).mpr edge),identity_image.mpr a⟩

theorem input_unique (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (s : PreservesRows F e o) (t : U=Entries F o ∨ RankTest.Readout F e o U)
    (a : Intersects (Links (Entries F)) e U x)
    (b : Intersects (Links (Entries F)) e U y) : x=y := by
  have germ := ((rows_iff_range F r).mp s).1
  have d := r.source.diagonal.tests
  rcases t with rfl|v
  · have w {z} (m : Intersects (Links (Entries F)) e (Entries F o) z) : z=e := by
      apply (germ_iff r).mp germ
      rintro j mj u ⟨_,eq⟩
      subst u
      exact m _ mj e (first_row F r j)
    exact (w a).trans (w b).symm
  have run := (axis_run d).mp ((trace_iff d).mp ((readout_iff F r).mp v))
  exact Escape.at_most_one d ((germ_iff r).mp germ) run a b

theorem output_unique (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (s : PreservesRows F e o) (t : U=Entries F o ∨ RankTest.Readout F e o U)
    (g : LinkedPair (Entries F) M N)
    (a : Image (Links (Entries F)) e U M x)
    (b : Image (Links (Entries F)) e U M y) : x=y := by
  obtain ⟨_,ra,k,h⟩ := (consistent F r t g).mp a
  obtain ⟨_,_,l,m⟩ := (consistent F r t g).mp b
  obtain rfl := input_unique F r s t h m
  exact motion_single r.spine g ra l k

theorem report_of_image (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (s : PreservesRows F e o) (t : U=Entries F o ∨ RankTest.Readout F e o U)
    (g : LinkedPair (Entries F) M N) (a : Image (Links (Entries F)) e U M y) :
    Reports F e o U M := by
  obtain ⟨_,rx,u,_⟩ := (consistent F r t g).mp a
  obtain ⟨V,z,v,edge,b⟩ := report_point F r s (axis_motion r.spine g rx u)
  refine ⟨V,v,?_⟩
  intro w h
  obtain rfl := output_unique F r s t g a h
  exact ⟨z,edge,b⟩

theorem two_iff (F : X → X → X) (r : ReturnsAt (Entries F) e f o) :
    TwoRows F e o ↔ PreservesRows F e o := by
  refine ⟨two_cover F r,?_⟩
  intro s
  obtain ⟨U,t,a⟩ := zero_trace r ((rows_iff_invariant F r).mp s).1
  have w := (readout_iff F r).mpr t
  refine ⟨U,w,identity_image.mpr a,?_⟩
  intro M N g
  obtain ⟨_,m⟩ := g.1.1 e
  exact ⟨report_of_image F r s (.inl rfl) g (image_of (first_image F r) m),
    report_of_image F r s (.inr w) g (image_of a (g.fixes r.spine.origin r.spine.pin))⟩

theorem recover (F : X → X → X) (r : ReturnsAt (Entries F) e f o) :
    Lift F e o ↔ SymmetryTest.Reproduction F e o := by
  have d := r.source.diagonal.tests
  have at_zero {U} (t : RankTest.Readout F e o U) :=
    (window_survival F r (U:=U)).trans
      (simultaneous r ((trace_iff d).mp ((readout_iff F r).mp t)))
  constructor
  · intro h
    exact ⟨fun _ t => (at_zero t).mpr (active_of_lift F h t),two_cover F r (lift_two F r h)⟩
  intro h U t M N g
  have hit : ∃ x, Intersects (Links (Entries F)) e U x := by
    rcases t with rfl|v
    · exact ⟨e,first_image F r⟩
    exact (at_zero v).mp (h.1 _ v)
  obtain ⟨x,obs⟩ := hit
  obtain ⟨y,m⟩ := g.1.1 x
  exact ⟨⟨y,image_of obs m⟩,report_of_image F r h.2 t g (image_of obs m)⟩

theorem criterion (F : X → X → X) : Test F e f o ↔ SymmetryTest.Test F e f o :=
  ⟨fun h => ⟨h.1,(recover F ((ReflectionTest.local_iff F).mp h.1)).mp h.2⟩,
   fun h => ⟨h.1,(recover F ((ReflectionTest.local_iff F).mp h.1)).mpr h.2⟩⟩

#print axioms report_point
#print axioms input_unique
#print axioms output_unique
#print axioms report_of_image
#print axioms two_iff
#print axioms recover
#print axioms criterion
end OrbitTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
