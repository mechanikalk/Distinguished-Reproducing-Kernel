import CentreRoots

/- Two roots of the antipode, distinct even after passing to rows.
   Each determines a frame for both compact measurements. -/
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

theorem central_same_action (s : OrbitSource K e f o) (d : CentralMotion K D)
    (m : CentralMotion K M) (dx : D e x) (my : M e y) :
    SameAction (Links K) D M ↔ x=y := by
  have p := s.site.2.2
  refine ⟨fun h => p.axis (central_axis s m (.inl rfl) my) (h dx my),?_⟩
  rintro rfl
  exact fun da ma => parallel_rows p (central_parallel s d) (central_parallel s m)
    (p.bridge_pin (Transport.links d.1)) (p.bridge_pin (Transport.links m.1)) dx my da ma

theorem central_frames (s : OrbitSource K e f o) (x : X) :
    (∃ D, CentralMotion K D ∧ SquaresTo K D (HalfTurn (Links K)) ∧ D e x) ↔
      CoordinateRecovery (Links K) e f o x := by
  have g := s.diagonal.tests
  have h := g.1.geometry
  apply (central_image s x).symm.trans
  exact ⟨fun t => coordinate_bootstrap g.1
    ((rigid_frame_iff h).mpr ⟨(invariant_datum.mpr g).2,t⟩),
    fun t => ((rigid_frame_iff h).mp (coordinate_iff.mpr t).2).2⟩

theorem central_reading (s : OrbitSource K e f o) (g : RowGraph (Links K) e f o A) (x : X) :
    TablePhase A x ↔ CoordinateRecovery (Links K) e f o x :=
  (table_phase_image s.diagonal.tests.1.geometry g x).trans
    ((central_image s x).trans (central_frames s x))

theorem central_pair (s : OrbitSource K e f o) (h : CentreRoots K) :
    ∃ i j D M, i ≠ j ∧ Adjoint (Links K) e f i j ∧ HalfTurn (Links K) i j ∧
      CentralMotion K D ∧ CentralMotion K M ∧ D e i ∧ M e j ∧
      SquaresTo K D (HalfTurn (Links K)) ∧ SquaresTo K M (HalfTurn (Links K)) ∧
      ¬ SameAction (Links K) D M ∧
      (∀ H, CentralMotion K H → SquaresTo K H (HalfTurn (Links K)) →
        SameAction (Links K) H D ∨ SameAction (Links K) H M) ∧
      (∀ x, CoordinateRecovery (Links K) e f o x ↔ x=i ∨ x=j) ∧
      (∀ A, RowGraph (Links K) e f o A → ∀ x, TablePhase A x ↔ x=i ∨ x=j) ∧
      ∀ A, RowGraph (Links K) e f o A → ∀ x y a b, Adjoint (Links K) e f x y →
        (TableCoordinates A i x a b ↔ TableCoordinates A j y a b) := by
  have t := (centre_roots_iff s).mp h
  obtain ⟨i,_,pi,_⟩ := t.2.2
  have d := s.diagonal.tests
  have frame := (rigid_frame_iff t.1.geometry).mpr ⟨(invariant_datum.mpr d).2,pi⟩
  obtain ⟨j,ne,opp,adj,all,change⟩ := coordinate_pair t.1 frame
  obtain ⟨D,u,sq,di⟩ := (central_frames s i).mpr ((all i).mpr (.inl rfl))
  obtain ⟨M,v,sm,mj⟩ := (central_frames s j).mpr ((all j).mpr (.inr rfl))
  refine ⟨i,j,D,M,ne,adj,opp,u,v,di,mj,sq,sm,fun k =>
    ne ((central_same_action s u v di mj).mp k),?_,all,fun _ g x =>
      (central_reading s g x).trans (all x),change⟩
  intro H k r
  obtain ⟨x,hx⟩ := k.1.1 e
  exact ((all x).mp ((central_frames s x).mp ⟨H,k,r,hx⟩)).imp
    (central_same_action s k u hx di).mpr (central_same_action s k v hx mj).mpr

theorem roots_observation (s : OrbitSource K e f o) :
    CentreRoots K ↔ ∃ U, Source (Links K) e U :=
  (centre_roots_iff s).trans (phase_source_iff.trans
    ⟨fun r => r.2,fun r => ⟨s.diagonal.tests,r⟩⟩)

theorem roots_covered (s : OrbitSource K e f o) (h : Continuity.Cover (Links K) e) :
    CentreRoots K :=
  (centre_roots_iff s).mpr (covered_phases s.diagonal.tests h).1

#print axioms central_same_action
#print axioms central_frames
#print axioms central_reading
#print axioms central_pair
#print axioms roots_observation
#print axioms roots_covered
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
