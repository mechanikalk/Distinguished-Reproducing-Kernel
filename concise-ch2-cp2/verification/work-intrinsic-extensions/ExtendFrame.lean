import ExtendInput
import ExtendFinite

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

namespace ExtensionTest
open OrbitTest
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

variable {F : X → X → X}

theorem pair_partner (r : ReturnsAt (Entries F) e f o) (h : Copies F e o t) :
    Radial (Links (Entries F)) e t ∧ F e t=o := by
  obtain ⟨_,_,_,u,_⟩ := pair_exists r h
  obtain ⟨V,v,hit⟩ := unit_trace r (roots_trace r ((readout_iff F r).mp u))
  have inc := (included_iff r (unit_motion (Entries F)) (Eq.refl e)).mpr hit
  exact (pair_sound h ((readout_iff F r).mpr v) (x:=e) (y:=t)
    ⟨inc.1 _ _ rfl,inc.2 _ _ rfl⟩).2

theorem pair_unique (r : ReturnsAt (Entries F) e f o)
    (h : Copies F e o t) (g : Copies F e o v) : t=v := by
  obtain ⟨rt,et⟩ := pair_partner r h
  obtain ⟨rv,ev⟩ := pair_partner r g
  exact Marks.unique r.source.diagonal.tests (.inl rfl) rt rv
    (.inl ((zero_cell F r _ _).mp et)) (.inl ((zero_cell F r _ _).mp ev))

theorem pair_seen (r : ReturnsAt (Entries F) e f o) (h : Copies F e o t)
    (rx : Radial (Links (Entries F)) e x) (nx : ¬ Origin (Links (Entries F)) x) :
    MotionTest.Seen (Links (Entries F)) e x := by
  have d := r.source.diagonal.tests
  obtain ⟨y,ry,tag⟩ := Marks.total d rx
  have xy := tag.resolve_right (fun z => nx z.1)
  obtain ⟨U,u,g⟩ := (h x y).mp ⟨rx,ry,(zero_cell F r x y).mpr xy⟩
  exact (seen_zero_shift d rx ry xy).mpr
    ⟨U,(readout_iff F r).mp u,g.imp (pair_meets r) (pair_meets r)⟩

theorem pair_rows_all (r : ReturnsAt (Entries F) e f o) (h : Copies F e o t) :
    PreservesRows F e o := by
  refine (rows_iff_range F r).mpr ⟨pair_germ r h,(MotionTest.range_iff r).mpr ?_⟩
  exact (MotionTest.orbit_iff r).mpr ((MotionTest.seen_iff r.source.diagonal.tests).mp
    (fun _ => pair_seen r h))

theorem pair_from_point (r : ReturnsAt (Entries F) e f o)
    (rt : Radial (Links (Entries F)) e t) (et : F e t=o)
    (rx : Radial (Links (Entries F)) e x) (ry : Radial (Links (Entries F)) e y)
    (xy : Links (Entries F) x y) (hit : Intersects (Links (Entries F)) e U x) :
    PairAt (Entries F) e t U o x y := by
  have p := r.spine
  obtain ⟨_,_,g,me⟩ := ((datum_axis_orbit r.datum).1 _ ((p.aligned_axis _).mpr rx)).resolve_left
    (fun eq => (show Origin (Links (Entries F)) x from eq.symm ▸ p.origin) y xy)
  obtain ⟨v,hv⟩ := g.2.1.1 t
  have eq := Marks.unique r.source.diagonal.tests rx (axis_motion p g.swap rt hv) ry
    (.inl ((g.link me hv).mp ((zero_cell F r _ _).mp et))) (.inl xy)
  have inc := (included_iff r g me).mpr hit
  exact ⟨inc.1 _ _ me,eq ▸ inc.2 _ _ hv⟩

theorem pair_output (r : ReturnsAt (Entries F) e f o) (rows : PreservesRows F e o)
    (rt : Radial (Links (Entries F)) e t) (et : F e t=o)
    (u : RankTest.Readout F e o U) (q : PairAt (Entries F) e t U o x y) :
    let P := Links (Entries F)
    Radial P e x ∧ Radial P e y ∧ F x y=o := by
  obtain ⟨_,_,g,ty⟩ := q.2 o (.zero r.spine.origin)
  have entry := no_new_entries F r ((two_iff F r).mpr rows) u
    (x:=e) (y:=t) (z:=F x y) ⟨o,x,y,q.1,q.2,rfl⟩
  exact ⟨(surviving_contact F r q.1).1,axis_motion r.spine g.1.swap rt ty,entry.symm.trans et⟩

#print axioms pair_partner
#print axioms pair_unique
#print axioms pair_seen
#print axioms pair_rows_all
#print axioms pair_from_point
#print axioms pair_output
end ExtensionTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
