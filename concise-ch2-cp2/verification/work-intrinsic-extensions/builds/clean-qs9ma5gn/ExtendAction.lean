import ExtendRelation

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

variable {F : X → X → X} {d : X}

/- The comparison at each offset is determined even when we only
   require the zero entries to be reproduced at the original offset. -/
theorem pair_label (r : ReturnsAt (Entries F) e f o) (h : Copies F e o t)
    (u : RankTest.Readout F e o U) (q : PairAt (Entries F) e t U c x y) :
    let P := Links (Entries F)
    Radial P e x ∧ Radial P e y ∧ F x y=o := by
  obtain ⟨rt,et⟩ := pair_partner r h
  obtain ⟨_,_,g,ty⟩ := q.2 o (.zero r.spine.origin)
  have a := no_new_entries F r ((copy_two F r).mp ⟨_,h⟩) u
    (x:=e) (y:=t) (z:=F x y) ⟨c,x,y,q.1,q.2,rfl⟩
  exact ⟨(surviving_contact F r q.1).1,axis_motion r.spine g.1.swap rt ty,a.symm.trans et⟩

theorem pair_translate (r : ReturnsAt (Entries F) e f o) (h : Copies F e o t)
    (u : RankTest.Readout F e o U) (hit : Intersects (Links (Entries F)) e U z) :
    let P := Links (Entries F)
    PairAt (Entries F) e t U c x y ↔
      Projective.plus P e c z x ∧ Radial P e y ∧ F x y=o := by
  intro P
  have p := r.spine
  constructor
  · intro q
    obtain ⟨a,add,m⟩ := (survives_unit r q.1).2
    obtain rfl := input_unique F r (pair_rows_all r h) (.inr u) hit m
    exact ⟨add,(pair_label r h u q).2⟩
  rintro ⟨add,ry,eq⟩
  have edge := (zero_cell F r _ _).mp eq
  obtain ⟨M,N,g,me⟩ := shift_pair r add (fun nx => nx _ edge)
  obtain ⟨v,vn⟩ := g.2.1.1 t
  obtain ⟨rt,et⟩ := pair_partner r h
  have vy := Marks.unique r.source.diagonal.tests (pin_image p g me me).1
    (axis_motion p g.swap rt vn) ry (.inl ((g.link me vn).mp ((zero_cell F r _ _).mp et)))
    (.inl edge)
  obtain ⟨l,b⟩ := keep_pair g me add hit
  exact ⟨l _ _ me,vy ▸ b _ _ vn⟩

/- An active readout gives a partial bijection between offsets and
   ordered axial incidences. Its value determines its offset as well. -/
theorem pair_function (r : ReturnsAt (Entries F) e f o) (h : Copies F e o t)
    (u : RankTest.Readout F e o U) (a : PairAt (Entries F) e t U c x y)
    (b : PairAt (Entries F) e t U d v w) :
    (c=d ↔ x=v) ∧ (x=v ↔ y=w) := by
  have p := r.spine
  have ops := Seed.moves p.incidence p.moves
  have plus := p.incidence.projective_plus p.moves
  obtain ⟨z,_,hit⟩ := (survives_unit r a.1).2
  obtain ⟨sa,ry,xy⟩ := (pair_translate r h u hit).mp a
  obtain ⟨sb,rw,vw⟩ := (pair_translate r h u hit).mp b
  have g := (plus _ _ _).mp sa
  have k := (plus _ _ _).mp sb
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rintro rfl
    exact ops.single p.origin g k
  · rintro rfl
    exact ops.cancel p.origin (ops.commute p.origin g) (ops.commute p.origin k)
  · rintro rfl
    exact Marks.unique r.source.diagonal.tests g.1 ry rw
      (.inl ((zero_cell F r _ _).mp xy)) (.inl ((zero_cell F r _ _).mp vw))
  rintro rfl
  exact pin_column F r g.1 k.1 xy vw

#print axioms pair_label
#print axioms pair_translate
#print axioms pair_function
end ExtensionTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
