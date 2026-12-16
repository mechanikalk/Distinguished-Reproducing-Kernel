import ActionTrace
import ActionAlias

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

/- Each trace tests unordered incident pairs. The left endpoint
   survives at every mark. The other belongs to the paired orbit.
   The origin is the one point exempt from the endpoint requirement. -/
def Presents (K : X → X → X → Prop) (e o v : X) :=
  ∃ U, MotionTest.Trace (Links K) e U ∧
    (∃ a b, Left K e U o e a ∧ Partner K e b ∧ Links K a b) ∧
    ∀ a b, Left K e U o e a → Partner K e b → Links K a b → a=v ∨ b=v ∨ v=o

/- Move an arbitrary point into a report by a probe symmetry.
   A point already aligned to e has to be reported in place. -/
def Focus (K : X → X → X → Prop) (e o : X) :=
  ∀ x, ∃ v D, Coupled K D ∧ D x v ∧ (Aligned (Links K) e x → v=x) ∧ Presents K e o v

theorem in_place (h : Focus K e o) (a : Aligned (Links K) e x) : Presents K e o x := by
  obtain ⟨v,_,_,_,r,s⟩ := h x
  exact r a ▸ s

theorem report_trace (h : Focus K e o) : ∃ U, MotionTest.Trace (Links K) e U := by
  obtain ⟨_,_,_,_,_,U,t,_⟩ := h e
  exact ⟨U,t⟩

theorem contact_orbit (tr : MotionTest.Trace (Links K) e U) (l : Left K e U o e a) :
    Partner K e a := by
  obtain ⟨u,zero,_⟩ := trace_seed tr
  obtain ⟨M,N,g,m⟩ := l u (.zero zero)
  exact ⟨M,N,g.1,m⟩

theorem report_axis (h : Presents K e o v) : v=o ∨ Partner K e v := by
  obtain ⟨U,tr,⟨a,b,l,p,q⟩,test⟩ := h
  rcases test a b l p q with r|r|r
  · exact .inr (r ▸ contact_orbit tr l)
  · exact .inr (r ▸ p)
  exact .inl r

theorem anchor (h : Focus K e o) : Origin (Links K) o := by
  obtain ⟨_,t⟩ := report_trace h
  obtain ⟨u,zero,_⟩ := trace_seed t
  obtain ⟨_,_,⟨a,b,l,p,q⟩,test⟩ := in_place h ⟨u,zero_axis zero,fun _ => Iff.rfl⟩
  rcases test a b l p q with r|r|r
  · exact (zero b (r ▸ q)).elim
  · exact (zero a (links_swap (r ▸ q))).elim
  exact r ▸ zero

theorem focused_frame (h : Focus K e o) (swap : RawSwap K e f) : ProbeFrame K e f o := by
  obtain ⟨_,tr⟩ := report_trace h
  refine ⟨trace_contrast tr,fun _ a => report_axis (in_place h a),?_,swap⟩
  intro x
  obtain ⟨v,D,p,m,_,a⟩ := h x
  refine ⟨v,D,p,m,?_⟩
  rcases report_axis a with r|k
  · exact r.symm ▸ (show Aligned (Links K) e o from ⟨o,zero_axis (anchor h),fun _ => Iff.rfl⟩)
  exact k.aligned

#print axioms in_place
#print axioms report_trace
#print axioms contact_orbit
#print axioms report_axis
#print axioms anchor
#print axioms focused_frame

end ActionFrame
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
