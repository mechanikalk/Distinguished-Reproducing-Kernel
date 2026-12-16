import RowsTurnArea

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RowsTurn
open Seed Direction Generation Continuity AreaLaw
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Radial Plus Times Grid Origin)
open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open PencilMoves (product_axis zero_axis)
open Release RayCycle
open NativeIncidenceDiagram (Area)

variable {X : Type} {K : X → X → X → Prop} {e f o : X}
variable {D H T : X → X → Prop}
variable {Q : X → X → Prop} {a b c d i j k t u v w x y z : X}
variable {r s m n l g : X}

/-- The two graphs agree on the same ordered pair precisely when
    the input is axial and the output is its corresponding mark. -/
theorem rows_turn_coincide (p : Spine Q e f o) :
    (Cycle.Exchange Q e f a b ∧ Cycle.Plane Q e f o a b) ↔ Grid Q e f o a b := by
  have op := Seed.moves p.incidence p.moves
  constructor
  · rintro ⟨sw,_,_,_,ga,neg,gb⟩
    obtain ⟨rfl,_⟩ := p.incidence.coords p.moves (exchange_coords p sw ga) gb (fun _ => Iff.rfl)
    obtain rfl := p.pin (p.double_zero ⟨o,p.origin,neg⟩)
    exact p.incidence.strip _ _ _ p.origin ga ▸ gb
  intro g
  have ga := p.row_zero g.2.1
  exact ⟨⟨a,o,ga,g⟩,a,o,o,ga,op.plus_zero (zero_axis p.origin) p.origin,g⟩

/-- A transport with matched axial images has one multiplier for
    every row. The two original probes determine each new image. -/
theorem rows_turn_pinned (law : ReturnsAt K e f o) (tD : Transport K D)
    (da : D e a) (db : D f b) (g : Grid (Links K) e f o a b) :
    ∀ x u, D x u → ProjectiveScale (Links K) e a x u := by
  obtain ⟨p,anc,ab,_⟩ := geometry law
  have probes := (law.source.transport_probes D).mp tD
  have d := Transport.links tD
  have norm := (axes_norm p d da db anc).1
  obtain ⟨_,aj⟩ := adjoint_exists p g.2.1
  obtain ⟨_,prod⟩ := p.product aj.radial aj.1
  have unit : Times (Links K) e f a _ e := pair_unique p (line_pair p aj.radial aj prod) norm ▸ prod
  have se : ProjectiveScale (Links K) e a e a := by
    obtain ⟨_,dil,de⟩ := p.moves.dilations a aj.radial
    exact ⟨aj.radial,_,a,dil,de,de,fun _ => Iff.rfl⟩
  have sf := (exchange_scale p (reflection law).2.2.1 ((rows_turn_coincide p).mpr g).1 a).mp se
  intro x u dx
  obtain ⟨v,sv⟩ := scale_full p aj.radial x
  obtain ⟨_,_,xe,_⟩ := pair_value p x e
  obtain ⟨_,_,xf,_⟩ := pair_value p x f
  have row := axes_same p d da db
    ((Cycle.rotate_pair p ab aj unit sv se _).mp xe)
    ((Cycle.rotate_pair p ab aj unit sv sf _).mp xf)
    ((probe_pair p (probes.2.2 dx da) _).mp xe)
    ((probe_pair p (probes.2.2 dx db) _).mp xf)
  obtain ⟨ra,_,_,m,de,dx',rv⟩ := sv
  exact ⟨ra,_,_,m,de,dx',fun z => (rv z).trans (row z)⟩

/-- A transport whose pairs are all carried by the indicated scalar
    commutes with every label-preserving transport on incidence rows. -/
theorem rows_turn_scale_central (law : ReturnsAt K e f o) (tD : Transport K D)
    (sc : ∀ x u, D x u → ProjectiveScale (Links K) e a x u) : CentralMotion K D := by
  have p := law.spine
  have d := Transport.links tD
  apply parallel_central law.source d
  refine ⟨d.left,d.right,?_⟩
  intro k x y u v nk xu yv
  obtain ⟨l,kl⟩ := d.left k
  have nl : ¬ Origin (Links K) l := fun z => nk ((d.origin kl).mpr z)
  obtain ⟨_,_,_,m,_,h,row⟩ := sc _ _ kl
  have aligned : Aligned (Links K) k l := ⟨_,m.ray h,row⟩
  exact (bridge_pencil d kl xu yv).trans (p.aligned_probe nk nl aligned u v).symm

/-- The centre of the table can be recognized on a single pair of
    marks. Both graphs must take the image of e to the image of f. -/
theorem rows_turn_central_iff (law : ReturnsAt K e f o) (tD : Transport K D)
    (da : D e a) (db : D f b) :
    CentralMotion K D ↔
      Cycle.Exchange (Links K) e f a b ∧ Cycle.Plane (Links K) e f o a b := by
  have p := law.spine
  refine Iff.trans ?_ (rows_turn_coincide p).symm
  constructor
  · intro centre
    have sb := move_scale p (central_parallel law.source centre)
      (p.bridge_pin (Transport.links tD)) da db
    obtain ⟨_,_,az,ae,gb⟩ := scaled_axes p (p.incidence.mark p.origin) sb
    obtain rfl := p.incidence.rays.single az (p.times_zero_right sb.1)
    obtain rfl := p.incidence.rays.single ae (p.unit_right sb.1)
    exact gb
  exact fun g => rows_turn_scale_central law tD (rows_turn_pinned law tD da db g)

#print axioms rows_turn_coincide
#print axioms rows_turn_pinned
#print axioms rows_turn_scale_central
#print axioms rows_turn_central_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RowsTurn
