import RowsTurnBasis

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

/-- In the marked test, the area label itself is the second
    iterate of the first mark. Its compact zero against e supplies
    the sign. No square law or phase is required as an input. -/
theorem rows_turn_mark_iff (law : ReturnsAt K e f o) (tr : Transport K D)
    (da : D e a) (db : D f b) :
    (∃ t, D a t ∧ Area (Links K) e f a b t ∧ K e t o) ↔
      CentralMotion K D ∧ SquaresTo K D (HalfTurn (Links K)) := by
  obtain ⟨p,anc,_⟩ := geometry law
  constructor
  · rintro ⟨t,dt,ar,pole⟩
    have rt : Radial (Links K) e t := by
      obtain ⟨_,_,_,_,_,_,_,_,_,_,diff⟩ := ar
      exact ((p.incidence.projective_plus p.moves _ _ _).mpr diff).2.1
    obtain ⟨_,zo,neg⟩ := (anchor_edge p.incidence p.moves anc rt).mp ((compact_link law).mp pole)
    obtain rfl := p.pin zo
    have ez := ((p.incidence.projective_plus p.moves _ _ _).mpr neg).2.2.2
    have c := rows_turn_local_centre law tr da db dt ez neg ar
    exact ⟨c,(rows_turn_central_square law c da db neg).mpr ar⟩
  rintro ⟨c,sq⟩
  obtain ⟨t,dt⟩ := tr.1 a
  have g := (rows_turn_coincide p).mp ((rows_turn_central_iff law tr da db).mp c)
  have sc := rows_turn_pinned law tr da db g a t dt
  have rt := product_axis (scaled_value p g.2.1 sc)
  have neg := (p.incidence.projective_plus p.moves _ _ _).mp
    ⟨.inl rfl,rt,zero_axis p.origin,rows_turn_square_chain law sq da dt⟩
  exact ⟨t,dt,(rows_turn_central_square law c da db neg).mp sq,
    (compact_link law).mpr ((anchor_edge p.incidence p.moves anc rt).mpr ⟨o,p.origin,neg⟩)⟩

/-- The same three images determine the phase and the action of
    the transport on every row and every ordered area. -/
theorem rows_turn_mark_action (law : ReturnsAt K e f o) (tr : Transport K D)
    (da : D e a) (db : D f b) (dt : D a t) (ar : Area (Links K) e f a b t) (pole : K e t o) :
    let Q := Links K
    PhaseImage Q e a ∧ (∀ x u, D x u → ProjectiveScale Q e a x u) ∧
      (∀ x y u v r s, D x u → D y v → IntrinsicSum Q r s o →
        (Area Q e f x y r ↔ Area Q e f u v s)) ∧ CentreRoots K := by
  intro Q
  have p := law.spine
  obtain ⟨c,sq⟩ := (rows_turn_mark_iff law tr da db).mp ⟨t,dt,ar,pole⟩
  have ph := (central_image law.source a).mpr ⟨D,c,sq,da⟩
  have g := (rows_turn_coincide p).mp ((rows_turn_central_iff law tr da db).mp c)
  have sc := rows_turn_pinned law tr da db g
  exact ⟨ph,sc,fun _ _ _ _ _ _ xu yv => rows_turn_phase_area law ph (sc _ _ xu) (sc _ _ yv),
    (Cycle.roots law).mp ⟨a,(Cycle.phase_iff law).mpr ph⟩⟩

/-- The test is nondegenerate because its area label has a compact
    zero against the first mark and hence is different from o. -/
theorem rows_turn_selection (law : ReturnsAt K e f o) :
    CentreRoots K ↔ ∃ (D : X → X → Prop) (a b t : X), Transport K D ∧
      D e a ∧ D f b ∧ D a t ∧ Area (Links K) e f a b t ∧ K e t o := by
  constructor
  · intro roots
    obtain ⟨c,s,_⟩ := central_opposite law.source
    obtain ⟨D,ctr,sq⟩ := roots _ c s
    obtain ⟨a,da⟩ := ctr.1.1 e
    obtain ⟨b,db⟩ := ctr.1.1 f
    obtain ⟨t,dt,ar,pole⟩ := (rows_turn_mark_iff law ctr.1 da db).mpr ⟨ctr,sq⟩
    exact ⟨D,a,b,t,ctr.1,da,db,dt,ar,pole⟩
  rintro ⟨D,a,b,t,tr,da,db,dt,ar,pole⟩
  exact (rows_turn_mark_action law tr da db dt ar pole).2.2.2

#print axioms rows_turn_mark_iff
#print axioms rows_turn_mark_action
#print axioms rows_turn_selection
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RowsTurn
