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

/- One of the two endpoints of each incident pair is a meeting.
   The unit test pins that endpoint, then axial uniqueness pins its
   neighbour. Both orientations give a report of the requested point. -/
theorem focus_of_meets (r : ReturnsAt K e f o) (meet : Fibres.Meets (Links K) e f) :
    Focus K e o := by
  have p := r.spine
  have d := r.source.diagonal.tests
  have axis := datum_axis_orbit r.datum
  have rad {a : X} (pa : Partner K e a) := (p.aligned_axis a).mp pa.aligned
  have present (v : X) (pv : Partner K e v) : Presents K e o v := by
    obtain ⟨w,rw,tag⟩ := Marks.total d (rad pv)
    have edge := tag.resolve_right (fun h => pv.live p.unit h.1)
    have pw := (axis.1 w ((p.aligned_axis w).mpr rw)).resolve_left
      (fun eq => p.origin v (links_swap (eq ▸ edge)))
    have pair : ∃ a b U, Partner K e a ∧ Partner K e b ∧ Links K a b ∧
        PairedRun (Links K) e f U ∧ Intersects (Links K) e U a ∧ (a=v ∨ b=v) := by
      rcases meet.2.1 v w (rad pv) rw edge with ⟨U,g,h⟩ | ⟨U,g,h⟩
      · exact ⟨v,w,U,pv,pw,edge,g,h,.inl rfl⟩
      exact ⟨w,v,U,pw,pv,links_swap edge,g,h,.inr rfl⟩
    obtain ⟨a,b,U,pa,pb,ab,run,hit,which⟩ := pair
    have tr := (MotionTest.trace_iff d).mpr ((axis_run d).mpr run)
    refine ⟨U,tr,⟨a,b,(unit_at r (rad pa) (pa.live p.unit)).mpr hit,pb,ab⟩,?_⟩
    intro x y live py xy
    have px := contact_orbit tr live
    have hx := (unit_at r (rad px) (px.live p.unit)).mp live
    have xa := Escape.at_most_one d meet.2.2 run hx hit
    have yb := Marks.unique d (rad pa) (rad py) (rad pb) (.inl (xa ▸ xy)) (.inl ab)
    exact which.elim (fun h => .inl (xa.trans h)) (fun h => .inr (.inl (yb.trans h)))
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

#print axioms focus_of_meets
end ActionFrame
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
