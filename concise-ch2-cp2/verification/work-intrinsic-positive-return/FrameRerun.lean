import FrameImages

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 20000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.FrameJoint
open Seed Direction Generation Continuity AreaLaw
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Radial Origin)
open Release RayCycle SignedFrame
variable {X : Type} {K T : X → X → X → Prop} {D : X → X → Prop}
variable {e f o x y z u v w a b c : X}

/-- Independent choices from one relation form an exact event
    whenever the old labels are preserved on all those choices. -/
theorem collected_motion (r : ReturnsAt K e f o)
    (total : ∀ x, ∃ y, D x y)
    (move : ∀ x u y v c, D x u → D y v → (K x y c ↔ K u v c)) :
    let T := fun x y z => ∃ a b, D x a ∧ D y b ∧ K a b z
    WholeComparison T ∧ Expands K T ∧ D o o := by
  intro T
  have all : Agree K T := by
    intro x y z
    constructor
    · intro k
      obtain ⟨a,xa⟩ := total x
      obtain ⟨b,yb⟩ := total y
      exact ⟨_,_,xa,yb,(move _ _ _ _ _ xa yb).mp k⟩
    rintro ⟨a,b,xa,yb,k⟩
    exact (move _ _ _ _ _ xa yb).mpr k
  have w := datum_full r.datum
  obtain ⟨x,h⟩ := total o
  have old := (move _ _ _ _ _ h h).mp (r.1.1 o)
  exact ⟨w.congr all,expands w all,r.spine.pin ((Temperature.ball_compact_unit r old).mp rfl) ▸ h⟩

/-- No old diagonal or equality of the tables occurs in the test.
    At the first mark, ask only for a skew comparison on its ray.
    The transported table can propose its own marks. -/
theorem images_recover (r : ReturnsAt K e f o) (u : X) :
    let L := Dual (Links K) e false
    (∃ D : X → X → Prop, D o o ∧ D e u ∧ (∀ y, ∃ x, D x y) ∧
      WholeComparison (fun x y z => ∃ a b, D x a ∧ D y b ∧ K a b z) ∧
      Radial (fun x y => K x y o) e u ∧ ∃ a b, K u e a ∧ L u e b ∧ L a b o) ↔
    (∃ i, PhaseImage (Links K) e i ∧ ProjectiveScale (Links K) e i e u) := by
  intro L
  constructor
  · rintro ⟨D,zero,h,onto,again,rad,a,b,pos,neg,hit⟩
    have keep := (images_unit r zero onto (fun _ _ _ => Iff.rfl) again).2 u h
    obtain ⟨c,_,old,_⟩ := rises r e
    exact (signed_cell_iff r r.active).mp
      ⟨rad.resolve_left (signed_different r r.active pos neg hit),a,b,c,pos,neg,hit,old,(keep c).mpr old⟩
  intro cell
  obtain ⟨gap,a,b,c,pos,neg,hit,old,kept⟩ := (signed_cell_iff r r.active).mpr cell
  obtain ⟨D,h,total,onto,move,_⟩ := signed_whole_transport r r.active gap pos neg hit old kept
  obtain ⟨whole,_,zero⟩ := collected_motion r total
    (fun _ _ _ _ _ l k => (move _ _ _ _ _ l k).1)
  exact ⟨D,zero,h,onto,whole,.inr gap,a,b,pos,neg,hit⟩

theorem rerun_roots (r : ReturnsAt K e f o) :
    let L := Dual (Links K) e false
    (∃ u, ∃ D : X → X → Prop, D o o ∧ D e u ∧ (∀ y, ∃ x, D x y) ∧
      WholeComparison (fun x y z => ∃ a b, D x a ∧ D y b ∧ K a b z) ∧
      Radial (fun x y => K x y o) e u ∧ ∃ a b, K u e a ∧ L u e b ∧ L a b o) ↔
    CentreRoots K := by
  refine (exists_congr (images_recover r)).trans ?_
  exact (exists_congr fun _ => (signed_cell_iff r r.active).symm).trans (signed_row_roots r r.active)

#print axioms collected_motion
#print axioms images_recover
#print axioms rerun_roots
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.FrameJoint
