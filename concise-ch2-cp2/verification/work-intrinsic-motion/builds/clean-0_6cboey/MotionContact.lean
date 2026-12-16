import MotionOffset
import MotionGerm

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


/- Test only one axial incidence. The two sides may be supplied by
   unrelated choices at every prefix. -/
def Compatible (K : X → X → X → Prop) (e : X) (U : X → X → Prop) :=
  let P := Links K
  ∀ c v a b, Radial P e c → Radial P e v → P e v →
    Left K e U c e a → Right K e U c v b → P a b

theorem unique_of_contact (r : ReturnsAt K e f o) (run : AxisRun (Links K) e U)
    (ok : Compatible K e U)
    (hx : Intersects (Links K) e U x) (hy : Intersects (Links K) e U y) : x=y := by
  have d := r.source.diagonal.tests
  have p := d.1.geometry.spine
  have s := (axis_run d).mp run
  obtain ⟨c,a,b,rc,sx,sy,na,nb⟩ := shared_shift r (Escape.run_radial d s hx) (Escape.run_radial d s hy)
  obtain ⟨M,N,m,me⟩ := shift_pair r sx na
  obtain ⟨T,W,t,te⟩ := shift_pair r sy nb
  obtain ⟨_,v,_,rv,_,ve⟩ := d.1.geometry.anchor
  obtain ⟨w,vw⟩ := t.2.1.1 v
  have rw := p.parallel_axis t.swap.parallel (t.swap.fixes p.origin p.pin) rv vw
  have ev := p.symmetric ve
  have aw := ok c v a w rc rv ev ((keep_pair m me sx hx).1 _ _ me)
    ((keep_pair t te sy hy).2 _ _ vw)
  have eq := Marks.unique d rw (pin_image p m me me).1 (pin_image p t te te).1
    (.inl (p.symmetric aw)) (.inl ((t.swap.link vw te).mp ve))
  obtain rfl := eq
  have h := p.incidence.projective_plus p.moves
  exact (Seed.moves p.incidence p.moves).cancel p.origin ((h _ _ _).mp sx) ((h _ _ _).mp sy)

theorem extend_contact (r : ReturnsAt K e f o)
    (one : ∀ x y, Intersects (Links K) e U x → Intersects (Links K) e U y → x=y)
    (l : Left K e U c e a) : Returns K e U c := by
  obtain ⟨z,b,M,N,g,me,_,add,hit⟩ := persist_left r l r.spine.unit
  exact recombine r g me add hit (fun t h => one t z h hit)

theorem compatible_iff (r : ReturnsAt K e f o) (run : AxisRun (Links K) e U) :
    Compatible K e U ↔
      ∀ x y, Intersects (Links K) e U x → Intersects (Links K) e U y → x=y := by
  refine ⟨fun h _ _ => unique_of_contact r run h,?_⟩
  intro one c v a b _ _ ev l right
  have g : LinkedPair K (Left K e U c) (Right K e U c) := extend_contact r one l
  exact (g.link l right).mp ev

theorem contact_spreads (r : ReturnsAt K e f o) (run : AxisRun (Links K) e U)
    (a₀ : Left K e U c e a) (ok : Compatible K e U) :
    GermInvariant K e o ∧ ∀ V, AxisRun (Links K) e V → Compatible K e V := by
  have d := r.source.diagonal.tests
  obtain ⟨z,_,hit⟩ := (survives_unit r a₀).2
  have unit := Escape.source_one d ((axis_run d).mp run) hit
    (fun t h => unique_of_contact r run ok h hit)
  refine ⟨(germ_iff r).mpr unit,?_⟩
  intro V live
  exact (compatible_iff r live).mpr (fun _ _ => Escape.at_most_one d unit ((axis_run d).mp live))

#print axioms Compatible
#print axioms unique_of_contact
#print axioms extend_contact
#print axioms compatible_iff
#print axioms contact_spreads
end MotionTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
