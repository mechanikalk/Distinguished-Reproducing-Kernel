import StateExchangeReturn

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


/-- Even occupancy is unnecessary for the double negation.
    If e were silent, an edge anywhere would imply activity at e.
    With every point silent a single image of its row would exhaust X. -/
theorem se_active (g : OrbitEquation K e f o) (ax : pp_axis K e o)
    (many : ∃ a b : X, a≠b) : ¬ Origin L e := by
  intro he
  have silent (x : X) : Origin L x := by
    intro y xy
    have pop : Seed.Populated K :=
      xy.elim (fun ⟨_,_,k,_⟩ => ⟨_,_,_,k⟩) (fun ⟨_,_,k,_⟩ => ⟨_,_,_,k⟩)
    exact lg_active (g.productive.mp pop) (pp_cover ax) g many he
  have all (x : X) : x=o := by
    apply (ax x ⟨x,zero_axis (silent x),fun _ => Iff.rfl⟩).resolve_right
    rintro ⟨M,N,m,p⟩
    have single (z : X) : z=x := by
      obtain ⟨u,uz⟩ := m.1.2.1 z
      exact (p z).mp ⟨u,fun v => ⟨fun l => (he v l).elim,fun l => (silent u v l).elim⟩,uz⟩
    obtain ⟨a,b,ne⟩ := many
    exact ne ((single a).trans (single b).symm)
  obtain ⟨a,b,ne⟩ := many
  exact ne ((all a).trans (all b).symm)

theorem se_weak (g : OrbitEquation K e f o) (ax : pp_axis K e o)
    (near : lg_near K e) (many : ∃ a b : X, a≠b) :
    ¬¬ ∃ i, Partner K f i ∧ ReturnsAt K e i o :=
  fun no => se_active g ax many (fun _ ex => no (se_return g ax near many ex))

/-- One occupied cell in the first column at the predecessor, plus
    addresses, converts the double negation into an actual return. -/
theorem se_close (g : OrbitEquation K e f o) (ax : pp_axis K e o)
    (near : lg_near K e) (many : ∃ a b : X, a≠b)
    (addr : ∀ u, Address K e u) (sl : Slide L f M) (oe : M o e)
    (xo : M x o) (cell : K x e z) : ∃ i, Partner K f i ∧ ReturnsAt K e i o := by
  have weak := se_weak g ax near many
  have ho : Origin L o := by
    intro y oy
    apply weak
    rintro ⟨_,_,r⟩
    exact r.spine.origin y oy
  have zo := (pp_cover ax z ⟨_,lg_radial g cell,fun _ => Iff.rfl⟩).resolve_right (by
    intro p
    apply weak
    rintro ⟨i,pi,r⟩
    have si : Slide L i M := ⟨sl.toParallel,fun h => (cm_partner_same pi _ _).mpr (sl.along h)⟩
    have eq := datum_functional r.datum _ _ _ _ cell (lg_predecessor r si oe xo)
    exact p.live r.active (eq.symm ▸ ho))
  have hit : Links K e x := .inr ⟨o,e,zo ▸ cell,lg_constant g ⟨_,_,_,cell⟩ ho addr⟩
  exact se_return g ax near many hit

theorem se_column :
    ((∃ f, OrbitEquation K e f o) ∧ pp_axis K e o ∧ lg_near K e ∧
      (∃ a b : X, a≠b) ∧ (∀ x, ∃ z, K x e z)) ↔ ∃ i, ReturnsAt K e i o := by
  constructor
  · rintro ⟨⟨_,g⟩,ax,near,many,col⟩
    obtain ⟨_,ee⟩ := col e
    obtain ⟨_,sl,oe⟩ := (g.productive.mp ⟨_,_,_,ee⟩).slides
    obtain ⟨x,xo⟩ := sl.onto o
    obtain ⟨_,cell⟩ := col x
    have addr (u : X) : Address K e u := by
      obtain ⟨_,k⟩ := col u
      exact ((g.read _ _ _).mp k).1
    obtain ⟨i,_,r⟩ := se_close g ax near many addr sl oe xo cell
    exact ⟨i,r⟩
  rintro ⟨_,r⟩
  exact ⟨⟨_,r.2⟩,pp_axis_of r,fun z _ => r.rawOrient z,
    px_many (px_cross_of_return r),fun x => Escape.table_value r x e⟩

#print axioms se_active
#print axioms se_weak
#print axioms se_close
#print axioms se_column
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
