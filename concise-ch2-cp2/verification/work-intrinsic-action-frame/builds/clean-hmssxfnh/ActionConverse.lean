import ActionInput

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

namespace ActionFrame
open SymReturn
open ExtensionTest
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

/- Copying supplies an unordered report for every paired image.
   If its surviving endpoint is the neighbour of the requested
   image, uniqueness on the axis pins the other endpoint. -/
theorem focus_of_copy (r : ReturnsAt (Entries F) e f o) (cp : Copies F e o t) :
    Focus (Entries F) e o := by
  let K := Entries F
  have p := r.spine
  have d := r.source.diagonal.tests
  have axis := datum_axis_orbit r.datum
  have present (v : X) (hv : Partner K e v) : Presents K e o v := by
    have rv := (p.aligned_axis v).mp hv.aligned
    obtain ⟨M,N,pair,mv⟩ := hv
    obtain ⟨U,tr,⟨a,l⟩,test⟩ := SymReturn.orbit_report r cp M N v pair mv
    obtain ⟨b,rb,tag⟩ := Marks.total d (surviving_contact F r l).1
    have edge := tag.resolve_right (fun q => (survives_unit r l).1 q.1)
    have pb := (axis.1 b ((p.aligned_axis b).mpr rb)).resolve_left
      (fun eq => p.origin a (links_swap (eq ▸ edge)))
    refine ⟨U,tr,⟨a,b,l,pb,edge⟩,?_⟩
    intro x y live other xy
    rcases test x live with eq|vx
    · exact .inl eq
    exact .inr (.inl (Marks.unique d (surviving_contact F r live).1
      ((p.aligned_axis y).mp other.aligned) rv (.inl xy) (.inl (links_swap vx))))
  have report (v : X) (al : Aligned (Links K) e v) : Presents K e o v := by
    rcases axis.1 v al with eq|pv
    · obtain ⟨U,tr,hit,_⟩ := present e (pair_self K e)
      exact ⟨U,tr,hit,fun _ _ _ _ _ => .inr (.inr eq)⟩
    exact present v pv
  intro x
  rcases align_cases r e x with al|no
  · have id : Coupled K Eq := by
      refine ⟨fun _ => ⟨_,rfl⟩,fun _ => ⟨_,rfl⟩,?_⟩
      rintro _ _ _ _ rfl rfl _ _ _
      exact Iff.rfl
    exact ⟨x,Eq,id,rfl,fun _ => rfl,report x al⟩
  obtain ⟨v,D,c,xv,al⟩ := r.rawOrient x
  exact ⟨v,D,c,xv,fun a => (no a).elim,report v al⟩

#print axioms focus_of_copy
end ActionFrame
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
