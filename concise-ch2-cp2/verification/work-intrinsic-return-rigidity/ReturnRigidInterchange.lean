import ReturnRigidLast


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

/-- A bridge carrying e to o must interchange the marks. -/
theorem rr_exchange (h : rb_constraints Q e o) (neq : e≠o) (fixed : rb_still Q e) (ee : Q e e)
    (d : Bridge Q Q D) (eo : D e o) : D o e := by
  obtain ⟨miss,axis,_⟩ := rr_axis h neq fixed ee
  obtain ⟨x,xe⟩ := d.right e
  have dis : ¬ ∃ z, Q e z ∧ Q x z := by
    rintro ⟨z,ez,xz⟩
    obtain ⟨w,zw⟩ := d.left z
    exact miss ⟨w,(d.edge xe zw).mp xz,(d.edge eo zw).mp ez⟩
  have eq := (axis x (.inr dis)).resolve_left fun eq =>
    dis ⟨e,ee,eq.symm ▸ ee⟩
  exact eq ▸ xe

theorem rr_loops (h : rb_constraints Q e o) (neq : e≠o) (fixed : rb_still Q e) (ee : Q e e)
    (oo : Q o o) (x : X) : Q x x := by
  obtain ⟨_,_,d,xy,p,_⟩ := rr_turn h neq fixed ee x
  apply (d.edge xy xy).mpr
  rcases p with rfl|rfl
  · exact ee
  exact oo

/-- No quiet region contains both marks. Turn its base to e and
    one of the two quiet images to o. The other must turn to e,
    contradicting the radial address required of this same turn. -/
theorem rr_exclusive (h : rb_constraints Q e o) (neq : e≠o) (fixed : rb_still Q e) (ee : Q e e)
    (oo : Q o o) (qe : sx_quiet Q y e) (qo : sx_quiet Q y o) : False := by
  obtain ⟨G,g,ey⟩ := rr_orbit h neq fixed ee (rr_loops h neq fixed ee oo y)
  obtain ⟨x,xe⟩ := g.right e
  obtain ⟨T,t,xo,u,ue,hit⟩ := rr_away h neq fixed ee oo (rr_quiet g.flip ey xe qe)
  obtain ⟨v,vo,ve⟩ := rr_exchange h neq fixed ee (rr_compose g.flip t) ⟨x,xe,xo⟩
  have q := rr_quiet g.flip ey vo qo
  have row := t.flip.same_row ue ve
  exact hit.elim (fun b => q e (.inl rfl) ((row e).mp b))
    (fun b => q o (.inr (rr_axis h neq fixed ee).1) ((row o).mp b))

#print axioms rr_exchange
#print axioms rr_loops
#print axioms rr_exclusive
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
