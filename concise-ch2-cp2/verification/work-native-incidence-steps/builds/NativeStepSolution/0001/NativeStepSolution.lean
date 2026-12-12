import NativeStepReadback

/-! Existence, rigidity and reconstruction with all three proof
archives. The first equivalence starts with an observed pair. The final
existence theorem constructs the relation and all marked observations
before the original cells or any proof registers are supplied. -/
set_option genInjectivity false
set_option maxHeartbeats 3200000
set_option maxRecDepth 15000
namespace Concise.NativeIncidenceDiagram.TransferBook
open NativeRelationSelection (orthogonal)
open NativeClosureProof (Models)
open NativeIncidencePlane (Origin)
variable {X I : Type} {Q : X → X → Prop} {e f i : X} {k j : X → X → X}

def History (k j : X → X → X) (Q : X → X → Prop) (s t : Bool) (cells : I → X → X) :=
  ∃ q, Stores k j cells Q s t q ∧
    (∀ R a b r, Stores k j cells R a b r → R=Q ∧ a=s ∧ b=t ∧ r=q) ∧
    ∃ l : Relabel (@orthogonal 2) Q, ∀ n, ThreeBooks l q n

theorem solution (k j : X → X → X) (cells : I → X → X) :
    ReturnPair k j ↔ ∃ s t, History k j (Incidence k) s t cells ∧
      (Negative k ↔ s=false) ∧ (Negative j ↔ t=false) := by
  constructor
  · intro h
    obtain ⟨s,t,q,hs,hu⟩ := (storage_iff _ _ cells).mp ((return_point _ _).mp h)
    obtain ⟨l⟩ := (compatible_iff _).mp hs.1.runs.compatible
    have ho := hs.1.observed
    exact ⟨s,t,⟨q,hs,hu,l,hs.books l⟩,ho.2.2.2.1,ho.2.2.2.2⟩
  · rintro ⟨_,_,⟨_,h,_⟩,_⟩
    exact (return_point _ _).mpr h.1.observed.1

theorem Repairs.readouts (h : Repairs Q e f i) (s t : Bool) :
    ∃ k j, Observes Q e f s t k j ∧ Incidence k=Q ∧ Incidence j=Q ∧
      (∀ v w, Observes Q e f s t v w → v=k ∧ w=j) ∧ ReturnPair k j ∧
      ∀ (I : Type) (cells : I → X → X), History k j Q s t cells := by
  have g := repairs_iff.mp h
  obtain ⟨k,j,ho,hk,hj,hs,ht,hu⟩ := g.unique_pair s t
  have pair : ReturnPair k j := (return_pair _ _).mpr (by
    unfold JointPair
    rw [hk]
    exact ⟨e,f,i,g,ho.joint⟩)
  refine ⟨k,j,ho,hk,hj,hu,pair,fun I cells => ?_⟩
  obtain ⟨a,b,hist,h₁,h₂⟩ := (solution k j cells).mp pair
  have he : a=s := by
    have eq := h₁.symm.trans hs
    cases a <;> cases s <;> simp at eq ⊢
  have hf : b=t := by
    have eq := h₂.symm.trans ht
    cases b <;> cases t <;> simp at eq ⊢
  rw [hk,he,hf] at hist
  exact hist

/-- Implication validity alone cannot justify replacing the requirement
that every true statement have a proof from other true statements. -/
theorem singleton_control (Q : Unit → Unit → Prop) :
    Models (Journal.meaning Q () () ()) Journal.rules ∧ Models (meaning Q () () ()) rules ∧
    ¬ Repairs Q () () () := by
  refine ⟨Journal.sound_rules _ _ _ _,sound_rules _ _ _ _,fun h => ?_⟩
  have g := (repairs_chart.mp h).motions
  obtain ⟨o,ho⟩ := g.reflection.origin
  cases o
  exact g.moves.unit_from_reflection g.reflection ho

/-- A single marked solution up to a unique incidence isomorphism.
No uniqueness of the signs or of unmarked point names is claimed. -/
theorem bootstrap :
    ∃ (X : Type) (Q : X → X → Prop) (e f i : X),
      Repairs Q e f i ∧ Full (Journal.meaning Q e f i) (meaning Q e f i) ∧
      (∀ (Y : Type) (R : Y → Y → Prop) (a b c : Y), Repairs R a b c →
        ∃ r : Relabel Q R, r.send e=a ∧ r.send f=b ∧ r.send i=c ∧
          (∀ u : Relabel Q R, u.send e=a → u.send f=b → u.send i=c → u.send=r.send) ∧
          ∀ s t k j v w, Observes Q e f s t k j → Observes R a b s t v w →
            ∀ x y, r.send (k x y)=v (r.send x) (r.send y) ∧
              r.send (j x y)=w (r.send x) (r.send y)) ∧
      ∀ s t, ∃ k j, Observes Q e f s t k j ∧ Incidence k=Q ∧ Incidence j=Q ∧
        (∀ v w, Observes Q e f s t v w → v=k ∧ w=j) ∧ ReturnPair k j ∧
        ∀ (I : Type) (cells : I → X → X), History k j Q s t cells := by
  obtain ⟨X,Q,e,f,i,h⟩ := exists_joint
  have p := repairs_iff.mpr h
  refine ⟨X,Q,e,f,i,p,joint_full.mp h,?_,p.readouts⟩
  intro Y R a b c g
  have q := repairs_iff.mp g
  obtain ⟨r,he,hf,hi,hu⟩ := h.rigid q
  exact ⟨r,he,hf,hi,hu,fun _ _ _ _ _ _ ha hb => h.intertwines q r he hf ha hb⟩

#print axioms solution
#print axioms Repairs.readouts
#print axioms singleton_control
#print axioms bootstrap
end Concise.NativeIncidenceDiagram.TransferBook
