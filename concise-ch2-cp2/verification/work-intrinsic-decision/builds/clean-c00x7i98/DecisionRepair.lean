import GapEntry

/- The grid instruction supplies the marked conjugate from the finite
   drawings. An unmarked mirror then realizes that conjugate on the plane. -/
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
open NativeIncidenceDiagram (LeanPencils PointGround PencilMoves Projection Reflection)

theorem restore_grid_point_iff :
    Restore (meaning Q e f i) 1 ↔ (LeanPencils Q e f → PointGround Q e f i) := by
  constructor
  · exact fun h g => restore_needs (n:=1) (xs:=[16]) rfl h g 16 (.head _)
  intro h g
  refine ⟨[16],fun a => Bool.noConfusion (show false=true from LocalCheck.present_iff.mpr a),?_,rfl⟩
  intro n hn
  cases hn with
  | head => exact h g
  | tail _ t => nomatch t

/-- The mirror need not specify the image of the third mark. -/
theorem restore_grid_motion_iff :
    InfiniteEquation (unionMeaning Q e f i) ↔
      Restore (meaning Q e f i) 1 ∧ PencilMoves Q e f ∧ Projection Q e f ∧ MirrorAt Q e f := by
  constructor
  · intro h
    have d := h.geometry.ground.2
    obtain ⟨g,ge,gf,_,test⟩ := d.reflection
    exact ⟨h.geometry.2.1,d.moves,d.projection,g,ge,gf,test⟩
  rintro ⟨h,m,p,g,ge,gf,test⟩
  have v := restore_grid_point_iff.mp h m.grid
  obtain ⟨j,opp,conj⟩ := v.finite.reverseImag
  have eq := ((Reflection.graph v.grid v.finite.origin m.make g ge test i j).mp conj).2
  have ref : Reflection Q e f i := ⟨g,ge,gf,eq ▸ opp,test⟩
  exact geometric_fixed_iff.mpr
    ⟨fun _ => m.grid,fun _ => ⟨v.noBox,v.limits⟩,fun _ => ⟨m,ref,p⟩⟩

theorem restore_grid_spine_iff (p : Spine Q e f o) :
    InfiniteEquation (unionMeaning Q e f i) ↔
      Restore (meaning Q e f i) 1 ∧ MirrorAt Q e f :=
  restore_grid_motion_iff.trans
    ⟨fun h => ⟨h.1,h.2.2.2⟩,fun h => ⟨h.1,Seed.moves p.incidence p.moves,p.projection,h.2⟩⟩

theorem restore_grid_tests_iff (d : DualTests Q e f o) :
    InfiniteEquation (unionMeaning Q e f i) ↔
      Restore (meaning Q e f i) 1 ∧ TwinRepresentative Q e f := by
  have g := d.1.geometry
  have p := g.spine
  apply (restore_grid_spine_iff p).trans
  apply and_congr Iff.rfl
  constructor
  · intro m
    exact contact_to_twin p g.anchor (contact_of_planar
      (planar_iff.mpr ⟨p.incidence,p.moves,m,p.orbits⟩))
  exact fun t => (twin_mobile d t).plane.mirror

theorem restore_grid_source_iff (s : OrbitSource K e f o) (twin : TwinRepresentative (Links K) e f) :
    Restore (meaning (Links K) e f i) 1 ↔ InfiniteEquation (unionMeaning (Links K) e f i) :=
  ⟨fun h => (restore_grid_tests_iff s.diagonal.tests).mpr ⟨h,twin⟩,fun h => h.geometry.2.1⟩

/-- The repaired mark is a recovered coordinate frame. -/
theorem restore_grid_selects (s : OrbitSource K e f o) (twin : TwinRepresentative (Links K) e f)
    (h : Restore (meaning (Links K) e f i) 1) : CoordinateRecovery (Links K) e f o i := by
  have t := ((restore_grid_source_iff s twin).mp h).geometry
  have p := s.site.2.2
  have image := (same_origin_support t p.sweep p.origin).2.2.1
  exact (central_frames s i).mp ((central_image s i).mp image)

#print axioms restore_grid_point_iff
#print axioms restore_grid_motion_iff
#print axioms restore_grid_spine_iff
#print axioms restore_grid_tests_iff
#print axioms restore_grid_source_iff
#print axioms restore_grid_selects
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
