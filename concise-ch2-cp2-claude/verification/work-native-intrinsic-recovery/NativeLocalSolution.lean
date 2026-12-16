import NativeLocalReadback
import NativeLocalSelection
import NativeLocalIndependence

/-! The three conditional repairs select one marked incidence
geometry up to a unique isomorphism. They also determine how to
identify redundant representatives in any local presentation.
The histories carry the four proof archives at every time. -/
set_option genInjectivity false
set_option maxHeartbeats 3200000
set_option maxRecDepth 15000
namespace Concise.NativeIncidenceDiagram.LocalBook
open NativeRelationSelection (orthogonal)
open TransferBook (Observes)
variable {X I : Type} {Q : X → X → Prop} {e f i : X} {k j : X → X → X}

def History (k j : X → X → X) (Q : X → X → Prop) (s t : Bool) (cells : I → X → X) :=
  ∃ q, Stores k j cells Q s t q ∧
    (∀ R a b r, Stores k j cells R a b r → R=Q ∧ a=s ∧ b=t ∧ r=q) ∧
    ∃ l : Relabel (@orthogonal 2) Q, ∀ n, FourBooks l q n

theorem solution (k j : X → X → X) (cells : I → X → X) :
    ReturnPair k j ↔ ∃ s t, History k j (Incidence k) s t cells ∧
      (Negative k ↔ s=false) ∧ (Negative j ↔ t=false) := by
  constructor
  · intro h
    obtain ⟨s,t,q,hs,hu⟩ := (storage_iff _ _ cells).mp ((return_point _ _).mp h)
    obtain ⟨l⟩ := (compatible_iff _).mp hs.2.1.compatible
    have ho := hs.1.1.observed
    exact ⟨s,t,⟨q,hs,hu,l,hs.books l⟩,ho.2.2.2.1,ho.2.2.2.2⟩
  · rintro ⟨_,_,⟨_,h,_⟩,_⟩
    exact (return_point _ _).mpr h.1.1.observed.1

theorem Three.readouts (h : Three Q e f i) (s t : Bool) :
    ∃ k j, Observes Q e f s t k j ∧ Incidence k=Q ∧ Incidence j=Q ∧
      (∀ v w, Observes Q e f s t v w → v=k ∧ w=j) ∧ ReturnPair k j ∧
      ∀ (I : Type) (cells : I → X → X), History k j Q s t cells := by
  obtain ⟨k,j,ho,hk,hj,hu,hp,old⟩ := (TransferBook.repairs_iff.mpr h.joint).readouts s t
  refine ⟨k,j,ho,hk,hj,hu,(return_iff _ _).mpr hp,fun I cells => ?_⟩
  obtain ⟨_,prev,_,l,_⟩ := old I cells
  obtain ⟨q,g,_⟩ := extend prev
  exact ⟨q,g,fun _ _ _ _ h' => h'.unique g,l,g.books l⟩

theorem bootstrap :
    ∃ (X : Type) (Q : X → X → Prop) (e f i : X),
      Three Q e f i ∧ Full (meaning Q e f i) ∧ Repairs Q e f i ∧ Foundations Q e f ∧
      (∀ (Y : Type) (R : Y → Y → Prop) (a b c : Y), LocalData R a b c →
        ∃ u, Covers R Q u ∧ u a=e ∧ u b=f ∧ u c=i ∧
          (∀ x y, u x=u y ↔ ∀ z, R x z ↔ R y z) ∧
          ∀ v, Covers R Q v → v a=e → v b=f → v c=i → v=u) ∧
      (∀ (Y : Type) (R : Y → Y → Prop) (a b c : Y), Three R a b c →
        ∃ r : Relabel Q R, r.send e=a ∧ r.send f=b ∧ r.send i=c ∧
          (∀ u : Relabel Q R, u.send e=a → u.send f=b → u.send i=c → u.send=r.send) ∧
          ∀ s t k j v w, Observes Q e f s t k j → Observes R a b s t v w →
            ∀ x y, r.send (k x y)=v (r.send x) (r.send y) ∧
              r.send (j x y)=w (r.send x) (r.send y)) ∧
      ∀ s t, ∃ k j, Observes Q e f s t k j ∧ Incidence k=Q ∧ Incidence j=Q ∧
        (∀ v w, Observes Q e f s t v w → v=k ∧ w=j) ∧ ReturnPair k j ∧
        ∀ (I : Type) (cells : I → X → X), History k j Q s t cells := by
  obtain ⟨X,Q,e,f,i,h⟩ := TransferBook.exists_joint
  have p := repairs_joint.mpr h
  have d := p.three
  refine ⟨X,Q,e,f,i,d,d.full,p,d.foundations.1,fun _ _ _ _ _ t => unique_cover t p,?_,d.readouts⟩
  intro Y R a b c g
  obtain ⟨r,he,hf,hi,hu⟩ := h.rigid g.joint
  exact ⟨r,he,hf,hi,hu,fun _ _ _ _ _ _ ha hb => h.intertwines g.joint r he hf ha hb⟩

#print axioms solution
#print axioms Three.readouts
#print axioms bootstrap
end Concise.NativeIncidenceDiagram.LocalBook
