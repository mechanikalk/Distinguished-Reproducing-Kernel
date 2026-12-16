import PathLimit
import PathPull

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

namespace Driven
open ActionFrame (Active Focus Branches finite_branches single active_frame local_return of_function again twin_step)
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

/- The persistence test now ranges over the relational expression graph.
   The reporting and motion tests are unchanged. -/
def Persistent (K : X → X → X → Prop) (e f o : X) :=
  ActionFrame.Focus K e o ∧ RawSwap K e f ∧ OrbitEquation K e f o ∧
  ∀ U, Script (Links K) e U → ∃ x y, Links (Redo K e U) x y

theorem active (p : Persistent K e f o) : ActionFrame.Active K e f o :=
  ⟨p.1,p.2.1,p.2.2.1,fun U tr => p.2.2.2 U ⟨tr.1,tr.2.1⟩⟩

theorem complete_hits (a : ActionFrame.Active K e f o)
    (hits : ∀ U, Script (Links K) e U → ∃ z, Intersects (Links K) e U z) :
    Conditions K e f o := by
  have w := active_frame.mp a
  have r := (frame_returns.mp w).1
  have d := w.1.diagonal.tests
  obtain ⟨_,whole,j,g⟩ := paired_realization w
  have h := g.1
  have sw := realized_sweep whole g
  have a := Basis.intrinsic_iff.mpr h
  have m := mobile_of_sweep h sw
  refine conditions_iff.mpr ⟨d,exact_graph r (fun _ _ => Iff.rfl),j,
    a.geometry,a.orbit,a.cover,?_⟩
  apply (table_limit_iff m a.turning).mpr
  refine ⟨?_,((continuity_report h).feedback sw).2.2⟩
  intro V pr fast
  obtain ⟨U,sc,eq⟩ := script_down d ((generator_iff m).mpr a.turning) pr fast
  obtain ⟨z,hit⟩ := hits U sc
  obtain ⟨v,rfl⟩ := (flag_lift d.1.geometry.spine).onto z
  exact ⟨v,(sampled_iff h sw pr fast).mp ((eq v).mpr hit)⟩

theorem complete (p : Persistent K e f o) : Conditions K e f o := by
  apply complete_hits (active p)
  intro U sc
  obtain ⟨_,_,edge⟩ := p.2.2.2 U sc
  exact link_hit ((ActionFrame.criterion K).mp (active p)).1 edge

theorem meet_script (w : Conditions K e f o) (sc : Script (Links K) e U) :
    ∃ z, Intersects (Links K) e U z ∧ Radial (Links K) e z ∧
      ∀ x, Intersects (Links K) e U x → x=z := by
  obtain ⟨d,_,i,b⟩ := conditions_iff.mp w
  have p := d.1.geometry.spine
  have lft := flag_lift p
  have h := b.intrinsic.inputs
  have sw := full_sweep b
  obtain ⟨⟨j,gj,pr⟩,fast,eq⟩ := script_lift d sc
  have written := orient_printed ((generator_iff (mobile_of_sweep h sw)).mp gj) b.intrinsic.turning pr
  obtain ⟨v,lim⟩ := b.limits.finish written fast
  have hv := (sampled_iff h sw written fast).mpr lim
  obtain ⟨rv,one⟩ := sampled_one h sw written fast hv
  refine ⟨v.point,(eq v).mp hv,(lft.radial_iff (k:=east p) (.inl rfl) v).mp rv,?_⟩
  intro x hx
  obtain ⟨y,rfl⟩ := lft.onto x
  exact congrArg Flag.point (one y ((eq y).mpr hx))

#print axioms Persistent
#print axioms active
#print axioms complete_hits
#print axioms complete
#print axioms meet_script

end Driven
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
