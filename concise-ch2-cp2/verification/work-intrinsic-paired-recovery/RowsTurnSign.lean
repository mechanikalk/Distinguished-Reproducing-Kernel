import RowsTurnCentre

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

/-- The inverse scalar relation is obtained directly from the old
    products. This works for every pair of reciprocal scalars. -/
theorem rows_turn_inverse_scale (p : Spine Q e f o) (inv : Times Q e f j i e)
    (sc : ProjectiveScale Q e i x u) : ProjectiveScale Q e j u x := by
  obtain ⟨_,_,gx⟩ := p.cover x
  obtain ⟨_,_,ia,ib,gu⟩ := scaled_axes p gx sc
  exact (p.incidence.projective_scale p.moves _ _ _).mpr
    ⟨(product_axes inv).1,_,_,_,_,gu,p.inverse_undo inv ia,p.inverse_undo inv ib,gx⟩

/-- The scalar quarter-turn preserves the Hermitian table but
    reverses the signed bilinear area. The original area scales
    once in each argument. -/
theorem rows_turn_phase_area (law : ReturnsAt K e f o)
    (ph : PhaseImage (Links K) e i)
    (sx : ProjectiveScale (Links K) e i x u) (sy : ProjectiveScale (Links K) e i y v)
    (opp : IntrinsicSum (Links K) t w o) :
    Area (Links K) e f x y t ↔ Area (Links K) e f u v w := by
  obtain ⟨p,anc,ab,_⟩ := geometry law
  obtain ⟨_,ij,prod,z⟩ := (phase_image_iff p anc).mp ph
  obtain ⟨_,st,sw⟩ := (Cycle.twice_iff law ij prod z).mpr opp
  have undo {x u : X} (s : ProjectiveScale (Links K) e i x u) :=
    rows_turn_inverse_scale p (ab prod) s
  exact ⟨fun a => area_scale_second p ab (area_scale_first p a sx st) sy sw,
    fun b => area_scale_first p (area_scale_second p ab b (undo sy) (undo sw)) (undo sx) (undo st)⟩

/-- At matched axis images the oriented area is exactly the square
    of the scalar, whereas the diagonal reads its squared norm. -/
theorem rows_turn_mark_area (p : Spine Q e f o) (g : Grid Q e f o a b) :
    Area Q e f a b t ↔ Times Q e f a a t := by
  have op := Seed.moves p.incidence p.moves
  obtain ⟨_,sq⟩ := p.product g.2.1 g.2.1
  have oo := p.times_zero_left (zero_axis p.origin)
  refine (area_by_columns p (p.row_zero g.2.1) g sq oo t).trans ?_
  constructor
  · intro diff
    have eq := op.cancel p.origin (op.commute p.origin (op.plus_zero (product_axis sq) p.origin)) diff
    exact eq ▸ sq
  intro prod
  exact p.incidence.rays.single prod sq ▸ op.commute p.origin (op.plus_zero (product_axis prod) p.origin)

/-- Among central transports one area reading decides whether the
    motion squares to the half-turn on every row. -/
theorem rows_turn_central_square (law : ReturnsAt K e f o) (c : CentralMotion K D)
    (da : D e a) (db : D f b) (opp : Plus (Links K) e f e t o) :
    SquaresTo K D (HalfTurn (Links K)) ↔ Area (Links K) e f a b t := by
  obtain ⟨p,anc,_⟩ := geometry law
  have g := (rows_turn_coincide p).mp ((rows_turn_central_iff law c.1 da db).mp c)
  have sc := rows_turn_pinned law c.1 da db g
  refine Iff.trans ?_ (rows_turn_mark_area p g).symm
  constructor
  · intro square
    have ph := (central_image law.source a).mpr ⟨D,c,square,da⟩
    obtain ⟨_,ij,prod,z⟩ := (phase_image_iff p anc).mp ph
    obtain ⟨_,neg,sq,_⟩ := Cycle.product_cycle law ij prod z
    exact (Seed.moves p.incidence p.moves).cancel p.origin neg opp ▸ sq
  intro sq
  obtain ⟨_,ij⟩ := adjoint_exists p g.2.1
  obtain ⟨prod,z⟩ := Cycle.root law ij ((Cycle.edge_square p anc ij sq).mpr opp)
  intro x y u v xy yu xv
  have neg := (Cycle.twice_iff law ij prod z).mp ⟨y,sc _ _ xy,sc _ _ yu⟩
  exact (halfturn_bridge p).same_row ((half_iff p x u).mpr neg) xv

/-- No central square root of the half-turn can preserve the area
    of the original ordered marks. -/
theorem rows_turn_no_central_unit (law : ReturnsAt K e f o) (c : CentralMotion K D)
    (sq : SquaresTo K D (HalfTurn (Links K))) (da : D e a) (db : D f b) :
    ¬ Area (Links K) e f a b e := by
  have p := law.spine
  obtain ⟨_,neg⟩ := (Seed.moves p.incidence p.moves).solve p.origin (.inl rfl) (zero_axis p.origin)
  intro unit
  have area := (rows_turn_central_square law c da db neg).mp sq
  exact p.not_two ⟨o,p.origin,area_single p area unit ▸ neg⟩

#print axioms rows_turn_inverse_scale
#print axioms rows_turn_phase_area
#print axioms rows_turn_mark_area
#print axioms rows_turn_central_square
#print axioms rows_turn_no_central_unit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RowsTurn
