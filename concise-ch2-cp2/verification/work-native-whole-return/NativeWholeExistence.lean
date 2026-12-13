import NativeWholeFeedback
import NativeWholeWitness

/-! Empty input cannot reproduce itself. The statements distinguish stable propositions from actual evidence. -/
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

theorem feedback_nonempty (v : Agree K (Feedback K e f o)) : ¬ ¬ Populated K := by
  intro empty
  have zero (x : X) : Origin (KernelEdges K) x := fun y ⟨z,_,k,_⟩ => empty ⟨x,y,z,k⟩
  have same (x y : X) : SameRow (KernelEdges K) x y :=
    fun z => ⟨fun k => (zero x z k).elim,fun k => (zero y z k).elim⟩
  have slide : Slide (KernelEdges K) f (fun _ _ => True) := by
    refine ⟨⟨fun x => ⟨x,True.intro⟩,fun x => ⟨x,True.intro⟩,
      fun {k _ _ _ _} nk => (nk (zero k)).elim⟩,?_⟩
    exact fun {x y} _ z _ => same x y z
  have entry : ShiftEntry (KernelEdges K) e f o e e e :=
    ⟨e,_,.inl rfl,fun _ _ => Iff.rfl,slide,True.intro,True.intro⟩
  have endAt : Confirm (KernelEdges K) K e f o e :=
    fun _ u _ _ => ⟨u,⟨_,_,Scan.start,fun _ _ x y _ => same x y⟩,same u e⟩
  exact empty ⟨e,e,e,(v e e e).mpr ⟨e,e,e,entry,endAt,entry,.start⟩⟩

theorem feedback_force (site : IncidenceSite (KernelEdges K) e f o)
    (v : Agree K (Feedback K e f o)) {P : Prop} (read : Datum K e f o → P) : ¬ ¬ P :=
  fun no => feedback_nonempty v (fun w => no (read (reproduces_iff.mp ⟨site,w,v⟩)))

theorem feedback_live (site : IncidenceSite (KernelEdges K) e f o)
    (v : Agree K (Feedback K e f o)) : ¬ Origin (KernelEdges K) e :=
  fun h => feedback_force site v (fun d => d.spine.unit) (fun k => k h)

theorem feedback_cell (site : IncidenceSite (KernelEdges K) e f o)
    (v : Agree K (Feedback K e f o)) : ¬ ¬ K o e e :=
  feedback_force site v (fun d => (datum_input d).near.unit_row e)

theorem feedback_stability (site : IncidenceSite (KernelEdges K) e f o)
    (v : Agree K (Feedback K e f o)) :
    Datum K e f o ↔ ((¬ ¬ K o e e) → K o e e) :=
  ⟨fun d _ => (datum_input d).near.unit_row e,
   fun stable => reproduces_iff.mp ⟨site,⟨o,e,e,stable (feedback_cell site v)⟩,v⟩⟩

theorem feedback_observed (site : IncidenceSite (KernelEdges K) e f o)
    (v : Agree K (Feedback K e f o)) (hit : K x y z) :
    Datum K e f o := reproduces_iff.mp ⟨site,⟨x,y,z,hit⟩,v⟩

theorem feedback_edge (site : IncidenceSite (KernelEdges K) e f o)
    (v : Agree K (Feedback K e f o)) (hit : KernelEdges K x y) :
    Datum K e f o := by
  obtain ⟨_,_,k,_⟩ := hit
  exact feedback_observed site v k

#print axioms feedback_nonempty
#print axioms feedback_force
#print axioms feedback_live
#print axioms feedback_cell
#print axioms feedback_stability
#print axioms feedback_observed
#print axioms feedback_edge
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
