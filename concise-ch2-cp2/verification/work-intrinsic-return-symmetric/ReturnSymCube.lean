import ReturnNormEntry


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

/-- One column of mutual readings. Reproduce a reading by two reversed
    outputs. If these differ, their self-reading must also reproduce
    the old label in the column picked by the zero comparison. -/
def sy_cube_test (K : X → X → X → Prop) (e o : X) :=
  ∃ h j, K h e j ∧ K j e o ∧
    ∀ x d, K x e d → K e x d → ∃ a s t u,
      K a e s ∧ K e a t ∧ K s t u ∧ K d e u ∧
        (s=t ∨ ∃ v, K s s v ∧ K d j v)

theorem sy_cube_pole (r : ReturnsAt K e f o) (he : K h e j) (je : K j e o) :
    Plus (Links K) e f e j o := by
  obtain ⟨p,anc,_⟩ := geometry r
  obtain ⟨z,hz,sum⟩ := (anchor_edge p.incidence p.moves anc (lg_radial r.2 he)).mp
    (links_swap ((compact_link r).mp je))
  exact p.pin hz ▸ sum

theorem sy_cube_build (r : ReturnsAt K e f o) (hist : script_sign_history K) :
    sy_cube_test K e o := by
  obtain ⟨p,_,comm,_⟩ := geometry r
  obtain ⟨h,j,he,_,je,_⟩ := pp_pole r
  have neg := sy_cube_pole r he je
  have fj := (antipode_data p neg).1
  refine ⟨h,j,he,je,?_⟩
  intro x d xe ex
  obtain ⟨a,s,t,ae,ea,sq⟩ := pp_root r hist xe
  obtain ⟨u,st,de⟩ := pp_square r ae ea sq
  refine ⟨a,s,t,u,ae,ea,st,de,?_⟩
  have adj := Cycle.flip r ae ea
  obtain ⟨z,tt⟩ := p.product adj.1 adj.1
  have eq := adjoint_unique p (Cycle.flip r xe ex) (adj.product p adj sq tt)
  rcases (ordered_heat_square_sign p comm sq tt).mp eq with same|opp
  · exact .inl same
  obtain ⟨b,sb⟩ := p.product adj.radial adj.1
  obtain ⟨c,dc⟩ := p.product (product_axis sq) fj.1
  have op := Seed.moves p.incidence p.moves
  obtain rfl := op.cancel p.origin (p.left_dist opp sq sb (p.times_zero_right adj.radial))
    (p.left_dist neg (p.unit_right (product_axis sq)) dc (p.times_zero_right (product_axis sq)))
  obtain ⟨v,ss⟩ := Escape.table_value r s s
  exact .inr ⟨v,ss,Range.copy_entry r ss (line_pair p adj.radial adj sb)
    (line_pair p (product_axis sq) fj dc)⟩

theorem sy_cube_read (r : ReturnsAt K e f o) (he : K h e j) (je : K j e o)
    (fd : Adjoint (Links K) e f d d) (ae : K a e x) (ea : K e a y)
    (xy : K x y u) (de : K d e u) (part : x=y ∨ ∃ v, K x x v ∧ K d j v) :
    (∃ z, Adjoint (Links K) e f z z ∧ Times (Links K) e f z z d) ∨
    ∃ b, Plus (Links K) e f d b o ∧ SquareValue (Links K) e f b := by
  obtain ⟨p,_,ab,_⟩ := geometry r
  have adj := Cycle.flip r ae ea
  obtain ⟨z,mul⟩ := p.product adj.radial adj.1
  have pair := line_pair p adj.radial adj mul
  rcases part with rfl|⟨v,xx,dj⟩
  · have eq := read_self r xy de pair pair (p.unit_pair fd.1)
      (line_pair p (.inl rfl) fd (p.unit_left fd.1))
    exact .inl ⟨x,adj,eq ▸ mul⟩
  have neg := sy_cube_pole r he je
  have fj := (antipode_data p neg).1
  obtain ⟨c,dc⟩ := p.product fd.1 fj.1
  have eq := read_self r xx dj pair pair (line_pair p fd.1 fj dc)
    (line_pair p fj.1 fd (ab dc))
  exact .inr ⟨c,p.left_dist neg (p.unit_right fd.1) dc (p.times_zero_right fd.1),
    x,y,adj,eq ▸ mul⟩

#print axioms sy_cube_test
#print axioms sy_cube_pole
#print axioms sy_cube_build
#print axioms sy_cube_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
