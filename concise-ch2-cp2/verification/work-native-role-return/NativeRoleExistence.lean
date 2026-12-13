import NativeRoleGround
import NativeRoleCollision

/-! An empty graph already entails a cell. With the pencil assumptions, the one remaining stability test concerns the unit cell alone. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l d m n : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}


variable {M N D : X → X → Prop} {h : X} {B W : X → Prop} {A : X → X → X → X → Prop}
variable {G F H : (X → X → Prop) → Prop}

theorem derives_nonempty (v : Agree K (Derives (Participation K) K e f o)) :
    ¬ ¬ Populated K := by
  intro empty
  have no (x y : X) : ¬ KernelEdges K x y := fun ⟨z,_,h,_⟩ => empty ⟨x,y,z,h⟩
  have zero (x : X) : Origin (Participation K) x :=
    fun _ ⟨u,w,_,_,l⟩ => l.elim (no u w) (no w u)
  have same (x y : X) : SameRow (Participation K) x y :=
    fun z => ⟨fun k => (zero x z k).elim,fun k => (zero y z k).elim⟩
  have slide : Slide (Participation K) f (fun _ _ => True) := by
    refine ⟨⟨fun x => ⟨x,True.intro⟩,fun x => ⟨x,True.intro⟩,
      fun {k _ _ _ _} nk => (nk (zero k)).elim⟩,?_⟩
    exact fun {x y} _ z _ => same x y z
  have entry : ShiftEntry (Participation K) e f o e e e :=
    ⟨e,_,.inl rfl,fun _ _ => Iff.rfl,slide,True.intro,True.intro⟩
  have endAt : TableReturnTo (Participation K) K e f o e :=
    ⟨e,⟨_,_,Scan.start,fun _ _ x y _ => same x y⟩,same e e⟩
  apply empty
  exact ⟨e,e,e,(v e e e).mpr (derives_scan _ K e f o e e e ⟨e,e,e,entry,endAt,entry,.start⟩)⟩

theorem derives_cell (w : PencilSite (Participation K) e f o)
    (v : Agree K (Derives (Participation K) K e f o)) : ¬ ¬ K o e e :=
  fun no => derives_nonempty v (fun live => no ((show Founded K e f o from ⟨w,live,v⟩).expansion.unit e))

theorem derives_stability (w : PencilSite (Participation K) e f o)
    (v : Agree K (Derives (Participation K) K e f o)) :
    Founded K e f o ↔ ((¬ ¬ K o e e) → K o e e) :=
  ⟨fun g _ => g.expansion.unit e,fun stable => ⟨w,⟨o,e,e,stable (derives_cell w v)⟩,v⟩⟩

theorem Founded.order_obstruction (g : Founded K e f o) :
    ¬ OrderConflict (Participation K) e f :=
  (no_order_conflict g.expansion.spine).mpr g.order

theorem Founded.unit_unique (g : Founded K e f o) :
    ∀ y z, K o y z ↔ z=e :=
  fun y z => ⟨(g.expansion.order_iff y).mp g.order z,fun eq => eq.symm ▸ g.expansion.unit y⟩

theorem Founded.marks (g : Founded K e f o) (r : Founded K a b v) : o=v ∧ e=a :=
  feedback_marks (role_feedback.mp g.fixed) (role_feedback.mp r.fixed)

#print axioms derives_nonempty
#print axioms derives_cell
#print axioms derives_stability
#print axioms Founded.order_obstruction
#print axioms Founded.unit_unique
#print axioms Founded.marks
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
