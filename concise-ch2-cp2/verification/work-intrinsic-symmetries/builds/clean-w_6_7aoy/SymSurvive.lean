import SymAxis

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

namespace SymmetryTest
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


/- Each finite prefix only has to preserve a zero in column y.
   The motion and its image of the unit can vary with the mark. -/
def Observed (F : X → X → X) (e o : X) (U : X → X → Prop) (c y : X) :=
  let K := Entries F
  ∀ k, Mark (Links K) e k →
    ∃ M N a, Pass K e U c k M N ∧ M e a ∧ F a y=o

/- Projecting an arbitrary column onto the axis identifies its unique
   incident axial row whenever there is one. -/
theorem pin_column (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (ra : Radial (Links (Entries F)) e a) (rb : Radial (Links (Entries F)) e b)
    (ha : F a y=o) (hb : F b y=o) : a=b := by
  have p := r.spine
  obtain ⟨_,_,g⟩ := p.cover y
  have ya := p.symmetric ((zero_cell F r _ _).mp ha)
  have yb := p.symmetric ((zero_cell F r _ _).mp hb)
  exact Marks.unique r.source.diagonal.tests g.1 ra rb
    (.inl ((g.2.2.1 _ ra).mpr ya)) (.inl ((g.2.2.1 _ rb).mpr yb))

theorem observed_iff (F : X → X → X) (r : ReturnsAt (Entries F) e f o) :
    Observed F e o U c y ↔ ∃ a, Left (Entries F) e U c e a ∧ F a y=o := by
  have p := r.spine
  constructor
  · intro h
    obtain ⟨_,_,a,v,ma,hit⟩ := h o (.zero p.origin)
    have ra := (pin_image p v.1 ma ma).1
    refine ⟨a,?_,hit⟩
    intro k mk
    obtain ⟨M,N,b,w,mb,contact⟩ := h k mk
    have rb := (pin_image p w.1 mb mb).1
    exact ⟨M,N,w,pin_column F r rb ra contact hit ▸ mb⟩
  rintro ⟨a,h,hit⟩ k mk
  obtain ⟨M,N,v,ma⟩ := h k mk
  exact ⟨M,N,a,v,ma,hit⟩

theorem surviving_contact (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (h : Left (Entries F) e U c e a) :
    Radial (Links (Entries F)) e a ∧ ∃ y, F a y=o ∧ Observed F e o U c y := by
  obtain ⟨_,_,pass,me⟩ := h o (.zero r.spine.origin)
  have ra := (pin_image r.spine pass.1 me me).1
  obtain ⟨y,_,t⟩ := Marks.total r.source.diagonal.tests ra
  have z := (zero_cell F r a y).mpr (t.resolve_right (fun q => (survives_unit r h).1 q.1))
  exact ⟨ra,y,z,(observed_iff F r).mpr ⟨a,h,z⟩⟩

theorem survival_iff (F : X → X → X) (r : ReturnsAt (Entries F) e f o) :
    (∃ c y, Observed F e o U c y) ↔ ∃ c a, Left (Entries F) e U c e a := by
  constructor
  · rintro ⟨c,y,h⟩
    obtain ⟨a,l,_⟩ := (observed_iff F r).mp h
    exact ⟨c,a,l⟩
  rintro ⟨c,a,l⟩
  obtain ⟨_,y,_,h⟩ := surviving_contact F r l
  exact ⟨c,y,h⟩

/- Reproducing every zero of one nonzero axial row, without adding
   any, is equivalent to having just that one surviving image. -/
theorem sole_iff (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (ra : Radial (Links (Entries F)) e a) (na : ¬ Origin (Links (Entries F)) a) :
    (∀ y, Observed F e o U c y ↔ F a y=o) ↔
      ∀ b, Left (Entries F) e U c e b ↔ b=a := by
  constructor
  · intro h b
    constructor
    · intro l
      obtain ⟨rb,y,by',obs⟩ := surviving_contact F r l
      exact pin_column F r rb ra by' ((h y).mp obs)
    rintro rfl
    obtain ⟨y,_,t⟩ := Marks.total r.source.diagonal.tests ra
    have ay := (zero_cell F r _ _).mpr (t.resolve_right (fun q => na q.1))
    obtain ⟨x,l,xy⟩ := (observed_iff F r).mp ((h y).mpr ay)
    exact pin_column F r (surviving_contact F r l).1 ra xy ay ▸ l
  intro h y
  apply (observed_iff F r).trans
  constructor
  · rintro ⟨b,l,by'⟩
    exact (h b).mp l ▸ by'
  exact fun ay => ⟨a,(h a).mpr rfl,ay⟩

#print axioms Observed
#print axioms pin_column
#print axioms observed_iff
#print axioms surviving_contact
#print axioms survival_iff
#print axioms sole_iff
end SymmetryTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
