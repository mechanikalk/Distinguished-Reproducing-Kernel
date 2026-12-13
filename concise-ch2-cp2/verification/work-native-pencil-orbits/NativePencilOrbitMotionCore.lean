import NativePencilOrbitBase

/-! Transport of motions by correspondences. Both sides of a relation
may have several representatives, so the witnesses travel together. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
open Generation (Slide Slides)
open NativeIncidencePlane (Origin Same)
variable {X : Type} {Q M N D : X → X → Prop} {e f o k l : X}

def Via (D M : X → X → Prop) (x y : X) :=
  ∃ a b, D x a ∧ M a b ∧ D y b

def TracksPencil (Q D : X → X → Prop) (k l : X) :=
  ∀ {x y a b}, D x a → D y b → (Same Q k x y ↔ Same Q l a b)

theorem via_parallel (total : ∀ x, ∃ a, D x a) (onto : ∀ a, ∃ x, D x a)
    (tracks : ∀ k, ¬ Origin Q k → ∃ l, ¬ Origin Q l ∧ TracksPencil Q D k l)
    (m : Generation.Parallel Q M) : Generation.Parallel Q (Via D M) := by
  constructor
  · intro x
    obtain ⟨a,xa⟩ := total x
    obtain ⟨b,ab⟩ := m.total a
    obtain ⟨y,yb⟩ := onto b
    exact ⟨y,a,b,xa,ab,yb⟩
  · intro y
    obtain ⟨b,yb⟩ := total y
    obtain ⟨a,ab⟩ := m.onto b
    obtain ⟨x,xa⟩ := onto a
    exact ⟨x,a,b,xa,ab,yb⟩
  · rintro k x y u v nk ⟨_,_,xa,ab,ub⟩ ⟨_,_,yc,cd,vd⟩
    obtain ⟨_,nl,t⟩ := tracks k nk
    exact (t xa yc).trans ((m.compare nl ab cd).trans (t ub vd).symm)

theorem bridge_pencil (d : Bridge Q Q D) (dk : D k l) : TracksPencil Q D k l :=
  fun xa yb => ⟨d.same dk xa yb,d.flip.same dk xa yb⟩

theorem via_bridge (d : Bridge Q Q D) (m : Generation.Parallel Q M) :
    Generation.Parallel Q (Via D M) := by
  apply via_parallel d.left d.right _ m
  intro k nk
  obtain ⟨l,dk⟩ := d.left k
  exact ⟨l,fun zero => nk ((d.origin dk).mpr zero),bridge_pencil d dk⟩

theorem via_slide (d : Bridge Q Q D) (dk : D k l) (m : Slide Q l M) :
    Slide Q k (Via D M) := by
  refine ⟨via_bridge d m.toParallel,?_⟩
  rintro _ _ ⟨_,_,xa,ab,yb⟩
  exact (bridge_pencil d dk xa yb).mpr (m.along ab)

theorem via_motion (d : Generation.Parallel Q D) (nk : ¬ Origin Q k) (m : Slide Q k M) :
    Slide Q k (Via D M) := by
  refine ⟨via_parallel d.total d.onto (fun l nl => ⟨l,nl,d.compare nl⟩) m.toParallel,?_⟩
  rintro _ _ ⟨_,_,xa,ab,yb⟩
  exact (d.compare nk xa yb).mpr (m.along ab)

theorem parallel_join (m : Generation.Parallel Q M) (n : Generation.Parallel Q N) :
    Generation.Parallel Q (fun x y => ∃ a, M x a ∧ N y a) := by
  constructor
  · intro x
    obtain ⟨a,xa⟩ := m.total x
    obtain ⟨y,ya⟩ := n.onto a
    exact ⟨y,a,xa,ya⟩
  · intro y
    obtain ⟨a,ya⟩ := n.total y
    obtain ⟨x,xa⟩ := m.onto a
    exact ⟨x,a,xa,ya⟩
  · rintro k _ _ _ _ nk ⟨_,xa,ua⟩ ⟨_,yb,vb⟩
    exact (m.compare nk xa yb).trans (n.compare nk ua vb).symm

#print axioms Via
#print axioms TracksPencil
#print axioms via_parallel
#print axioms bridge_pencil
#print axioms via_bridge
#print axioms via_slide
#print axioms via_motion
#print axioms parallel_join
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
