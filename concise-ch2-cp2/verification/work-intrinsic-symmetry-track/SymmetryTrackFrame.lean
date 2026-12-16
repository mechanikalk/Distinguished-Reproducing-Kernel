import SymmetryTrackEdges


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}

local notation "L" => Links K

/-- Only the incidence row on the first pencil needs a representative.
    There is no comparison against an assigned scalar label. -/
theorem sx_address (r : Radial L e a) (h : Same L e x a) : Address K e x := by
  refine ⟨a,r,?_⟩
  intro M N t u m et eu
  exact (total_on_line h (m.1.aligned eu)).trans
    ((m.probe_row eu (fun _ => Iff.rfl)).symm.trans (m.probe_row et (fun _ => Iff.rfl)))

theorem sx_orient
    (turn : ∀ x, ∃ y D, ProbeSymmetry L D ∧ D x y ∧ Aligned L e y) : RawOrient K e := by
  intro x
  obtain ⟨y,D,m,xy,ay⟩ := turn x
  exact ⟨y,D,⟨m.1,m.2.1,fun a b _ _ p => rl_probes (m.2.2 a b) p⟩,xy,ay⟩

theorem sx_distinguish (g : br_base K e f o) (ho : Origin L o) (live : ¬ Origin L e)
    (ax : AxisOrbit K e o) (rot : RawOrient K e) (det : Detects L e f) :
    rl_detect L e f := by
  obtain ⟨_,m,me⟩ := g.2.2
  have nf := fun (h : Origin L f) => live (fun t q => ho t
    ((m.along me t (.inr (fun ⟨z,r,_⟩ => h z r))).mpr q))
  intro x y u v
  obtain ⟨_,p,px⟩ := rl_translate ho live ax (br_orient g rot) m.toParallel me x
  exact detects_row det (fun _ _ => links_swap) ho live nf p px u v

/-- Construct a transverse mark, preserving all rows. No scan,
    exponent or triangle of a comparison table occurs here. -/
theorem sx_frame (g : br_base K e f o) (row : ConstantRow K o e)
    (ho : Origin L o) (thin : Thin L) (ax : AxisOrbit K e o) (ex : L e x)
    (rot : RawOrient K e) (det : Detects L e f) :
    ∃ i, Partner K f i ∧ Trial K e i o ∧ Spine L e i o := by
  have ne : ¬ Origin L e := fun z => z _ ex
  have joint := sx_distinguish g ho ne ax rot det
  obtain ⟨_,pt,et⟩ := bn_probe g ho ax.1 ex
  obtain ⟨i,D,pi,h⟩ := br_exchange g ne ho ax joint rot
  have sep : rl_detect L e i := fun x y a b => joint x y a ((cm_partner_same pi x y).mp b)
  obtain ⟨ei,ie,_⟩ := se_swap h
  have c := se_coupled h sep et pt
  have w : Trial K e i o :=
    ⟨row,ho,ax,br_orient g rot,_,g.2.1 _ c,ei,ie,fun _ _ _ _ _ => c.stable⟩
  obtain ⟨M,m,oe⟩ := g.2.2
  have sl := (br_slide pi).mp m
  have site := w.site ne thin sep sl oe g.1
  exact ⟨i,pi,w,site.spine sl oe ne⟩

theorem sx_axis (s : Equivalent Q (Links (sx_edges Q e o)))
    (zero : Origin Q o) (ne : ¬ Origin Q e) (one : rl_once Q e o) :
    AxisOrbit (sx_edges Q e o) e o := by
  apply rl_axes_from _ ((s.origin o).mp zero) (fun z => ne ((s.origin e).mpr z))
  intro a ra
  rcases rl_one_hit ((bn_move_once s e o).mp one) ra with eq|⟨⟨_,_,m,ea⟩,pin⟩
  · exact .inl eq
  exact .inr ⟨⟨_,_,sx_shift_pair s m,ea⟩,pin⟩

#print axioms sx_address
#print axioms sx_orient
#print axioms sx_distinguish
#print axioms sx_frame
#print axioms sx_axis
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
