import ContactLeast
import fold.JointOrthogonal
import fold.JointFold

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
open NativeIncidencePlane (Power)

open ScriptSign Positive ReversalAxis
variable {T : X → X → Prop}

/-- The first leg of a two-step contact supplies the phase itself.
    No scalar, norm, sign or operator has to be chosen in advance. -/
theorem contact_phase_read (r : ReturnsAt K e f o) (g : Dilation (Links K) T)
    (ex : T e x) (xw : T x w) (hit : Links K w e) :
    ∃ y, Cycle.OrthogonalOutputs K x y := by
  obtain ⟨p,anc,ab,_⟩ := geometry r
  have xx := scaled_value p (g.ray ex)
    (show ProjectiveScale (Links K) e x x w from ⟨g.ray ex,T,w,g,ex,xw,fun _ => Iff.rfl⟩)
  obtain ⟨u,zero,neg⟩ := (anchor_edge p.incidence p.moves anc (product_axis xx)).mp
    (p.symmetric hit)
  obtain rfl := p.pin zero
  obtain ⟨y,xy,unit⟩ := script_sign_unit_root p ab xx (antipode_unit p neg)
  have yw := ab (p.associate xx unit (p.unit_right xy.radial))
  exact ⟨y,(Cycle.output_iff r).mpr ⟨xy,unit,(Seed.moves p.incidence p.moves).commute p.origin
    (p.left_dist neg (p.unit_right xy.1) yw (p.times_zero_right xy.1))⟩⟩

theorem contact_phase_write (r : ReturnsAt K e f o) (out : Cycle.OrthogonalOutputs K x y) :
    ∃ T w, Dilation (Links K) T ∧ T e x ∧ T x w ∧ Links K w e := by
  obtain ⟨p,anc,_,_⟩ := geometry r
  obtain ⟨adj,xy,sg⟩ := (Cycle.output_iff r).mp out
  obtain ⟨T,g,ex⟩ := p.moves.dilations x adj.radial
  obtain ⟨w,xw⟩ := g.total x
  have xx := scaled_value p adj.radial
    (show ProjectiveScale (Links K) e x x w from ⟨adj.radial,T,w,g,ex,xw,fun _ => Iff.rfl⟩)
  have neg := (Seed.moves p.incidence p.moves).commute p.origin
    (p.left_dist sg xx xy (p.times_zero_right adj.radial))
  exact ⟨T,w,g,ex,xw,p.symmetric ((anchor_edge p.incidence p.moves anc
    (product_axis xx)).mpr ⟨_,p.origin,neg⟩)⟩

theorem contact_phase (r : ReturnsAt K e f o) (eq : Equivalent Q (Links K)) :
    (∃ T x w, Dilation Q T ∧ T e x ∧ T x w ∧ Q w e) ↔ ordered_cycle K := by
  apply Iff.trans _ ((Cycle.roots r).trans (ordered_cycle_iff r).symm)
  constructor
  · rintro ⟨T,x,w,g,ex,xw,hit⟩
    exact ⟨x,contact_phase_read r ((eq.dilation T).mp g) ex xw ((eq _ _).mp hit)⟩
  rintro ⟨x,y,out⟩
  obtain ⟨T,w,g,ex,xw,hit⟩ := contact_phase_write r out
  exact ⟨T,x,w,(eq.dilation T).mpr g,ex,xw,(eq _ _).mpr hit⟩

theorem contact_antipode (p : Spine Q e f o) (anc : Anchor Q e) :
    ∃ D m, Dilation Q D ∧ D e m ∧ Q m e := by
  obtain ⟨m,neg⟩ := (Seed.moves p.incidence p.moves).solve p.origin
    (show Radial Q e e from .inl rfl) (zero_axis p.origin)
  have rm := (antipode_data p neg).1.1
  obtain ⟨D,d,em⟩ := p.moves.dilations m rm
  exact ⟨D,m,d,em,p.symmetric ((anchor_edge p.incidence p.moves anc rm).mpr ⟨_,p.origin,neg⟩)⟩

#print axioms contact_phase_read
#print axioms contact_phase_write
#print axioms contact_phase
#print axioms contact_antipode
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
