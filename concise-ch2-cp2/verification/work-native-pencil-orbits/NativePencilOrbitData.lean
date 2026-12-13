import NativePencilOrbitMarks

/-! The compact input tests all comparisons, without assuming that a correspondence acts as a function or is closed on equivalent rows. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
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
variable {e f g i j k x y z w o a b c d r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

def Transport (K : X → X → X → Prop) (S : X → X → Prop) :=
  (∀ x, ∃ u, S x u) ∧ (∀ u, ∃ x, S x u) ∧ KeepsLabels K S

def AlongTable (Q : X → X → Prop) (e f : X) (K : X → X → X → Prop) :=
  (∃ S, Transport K S ∧ S e f ∧ S f e ∧
    ∀ k x, Corner Q e f k → Radial Q k x → S x x) ∧
  ∀ x, ∃ S y, Transport K S ∧ S x y ∧ Radial Q e y ∧ ∀ z, S z y → ¬ x≠z

def CompactData (K : X → X → X → Prop) (e f o : X) :=
  let Q := KernelEdges K
  Marks Q e f o ∧ ¬ Origin Q e ∧
    (∃ M, Slide Q f M ∧ M o e) ∧ AlongTable Q e f K ∧ Contact Q e f ∧ Survey Q e f K true

def Paired (K L : X → X → X → Prop) (e f o : X) :=
  CompactData K e f o ∧ Survey (KernelEdges K) e f L false

theorem Transport.bridge (t : Transport K S) : Bridge (KernelEdges K) (KernelEdges K) S :=
  ⟨t.1,t.2.1,fun l r => KeepsLabels.edges t.2.2 l r⟩

theorem table_transport (t : TableAction K S) : Transport K S :=
  ⟨t.total,t.onto,t.compares⟩

theorem along_of_mobile (m : Mobile Q e f i) (b : Bool) (a : Agree K (Dual Q e b)) :
    AlongTable Q e f K := by
  have p := m.panel
  obtain ⟨u,v,w⟩ := switch_data p
  refine ⟨⟨_,table_transport (action_of_pair p b a (switch_action p)),u,v,
    fun _ _ k r => w k r⟩,?_⟩
  intro x
  obtain ⟨_,_,r,c,s⟩ := row_to_axis p (mobile_iff.mp m).2 x
  exact ⟨_,_,table_transport (action_of_pair p b a c),s,r,
    fun _ t => m.thin ((bridge_of_pair p c).flip.same_row s t)⟩

theorem CompactData.spine (h : CompactData K e f o) : Spine (KernelEdges K) e f o := by
  obtain ⟨m,n,s,⟨⟨_,d,u,v,test⟩,reach⟩,_⟩ := h
  refine m.spine ⟨_,d.bridge,u,v,fun k r => test _ _ k r⟩ ?_ n s
  intro x
  obtain ⟨_,_,act,rest⟩ := reach x
  exact ⟨_,_,act.bridge,rest⟩

theorem CompactData.drawing (h : CompactData K e f o) : Drawing (KernelEdges K) e f o := by
  have p := h.spine
  obtain ⟨_,_,_,_,c,total,mirror,_⟩ := h
  exact ⟨p.marks,p.exchange,p.orbits,
    p.compact_step (fun _ x => x) (total o) (fun x => total x e) mirror,c⟩

theorem compact_iff : CompactData K e f o ↔
    let Q := KernelEdges K
    Origin Q o ∧ Planar Q e f ∧ Agree K (Dual Q e true) := by
  constructor
  · intro h
    have m := (planar_iff.mp h.drawing.plane).mobile h.spine.origin
    exact ⟨h.spine.origin,h.drawing.plane,(survey_iff m.panel (m.bootstrap.clean e) true).mp
      h.2.2.2.2.2⟩
  · rintro ⟨ho,d,a⟩
    have p := spine_of_planar d ho
    have m := (planar_iff.mp d).mobile ho
    exact ⟨p.marks,p.unit,p.local_spine.slide,along_of_mobile m true a,contact_of_planar d,
      (survey_iff m.panel (m.bootstrap.clean e) true).mpr a⟩

theorem paired_iff : Paired K L e f o ↔
    let Q := KernelEdges K
    Origin Q o ∧ Planar Q e f ∧ Agree K (Dual Q e true) ∧ Agree L (Dual Q e false) := by
  constructor
  · rintro ⟨k,test⟩
    obtain ⟨ho,d,a⟩ := compact_iff.mp k
    have m := (planar_iff.mp d).mobile ho
    exact ⟨ho,d,a,(survey_iff m.panel (m.bootstrap.clean e) false).mp test⟩
  · rintro ⟨ho,d,a,b⟩
    have m := (planar_iff.mp d).mobile ho
    exact ⟨compact_iff.mpr ⟨ho,d,a⟩,(survey_iff m.panel (m.bootstrap.clean e) false).mpr b⟩

#print axioms Transport
#print axioms AlongTable
#print axioms CompactData
#print axioms Paired
#print axioms Transport.bridge
#print axioms table_transport
#print axioms along_of_mobile
#print axioms CompactData.spine
#print axioms CompactData.drawing
#print axioms compact_iff
#print axioms paired_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
