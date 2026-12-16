import NativeProjectiveBalanceDual

/-! A slide may also stop at any point with the same row. This survives the final step of a walk before any frame conditions are imposed. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational
open Seed Direction Generation
open NativeIncidencePlane (Origin Radial Grid Same Corner Plus Times Opposite Conjugate AddPoint)
open PencilMoves (zero_axis product_axis)
variable {X : Type} {Q M : X → X → Prop} {K : X → X → X → Prop}
variable {e f o x y z w a b c d r s u v l t j k : X}

theorem slide_rows (h : Slide Q f M) :
    Slide Q f (fun x y => ∃ z, M x z ∧ SameRow Q z y) := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro x
    obtain ⟨y,m⟩ := h.total x
    exact ⟨y,y,m,fun _ => Iff.rfl⟩
  · intro y
    obtain ⟨x,m⟩ := h.onto y
    exact ⟨x,y,m,fun _ => Iff.rfl⟩
  · rintro k x y u v ne ⟨a,ma,ra⟩ ⟨b,mb,rb⟩
    refine (h.compare ne ma mb).trans ⟨?_,?_⟩
    · exact fun s w rw => (ra w).symm.trans ((s w rw).trans (rb w))
    · exact fun s w rw => (ra w).trans ((s w rw).trans (rb w).symm)
  · rintro x y ⟨z,m,r⟩ w rw
    exact (h.along m w rw).trans (r w)

theorem shift_rows (h : ShiftBy Q e f o x y a) (r : SameRow Q a b) :
    ShiftBy Q e f o x y b := by
  obtain ⟨rx,ry,M,m,ox,ya⟩ := h
  exact ⟨rx,ry,_,slide_rows m,⟨x,ox,fun _ => Iff.rfl⟩,a,ya,r⟩

theorem walk_rows (h : Walk K e f o x y a) (r : SameRow (KernelEdges K) a b) :
    Walk K e f o x y b := by
  obtain ⟨c,t,g,⟨i,j,hist,⟨u,m,s⟩,tick⟩,stop⟩ := h
  exact ⟨c,t,g,⟨i,j,hist,⟨u,m,shift_rows s r⟩,tick⟩,stop⟩

theorem pin_unit (g : Agree K (Walk K e f o)) (row : ConstantRow K o e)
    (only : ∀ v, ConstantRow K o v → v=e) (r : SameRow (KernelEdges K) e b) : b=e :=
  only b fun y => (g o y b).mpr (walk_rows ((g o y e).mp (row y)) r)

#print axioms slide_rows
#print axioms shift_rows
#print axioms walk_rows
#print axioms pin_unit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational
