import NativeFlowClosed

/-! One closure test for the readings at a shared probe. At a marked
index the six values are witnessed together. Constants at the origin
and the unit are allowed as parameters for the probe. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow
open Seed
open NativeIncidencePlane (Origin Radial)
open Projective (Mark)
variable {X : Type} {Q : X → X → Prop} {e f i : X}

def Parameter (Q : X → X → Prop) (e i : X) (U : X → X → Prop) (x : X) :=
  At Q e i U x ∨ ((Origin Q x ∨ x=e) ∧ ∀ j, Mark Q e j → ∀ y, U j y ↔ y=x)

structure TableLimits (Q : X → X → Prop) (e f i : X) : Prop where
  finish : ∀ {U}, Printed Q e i U → FastGraph Q e U → ∃ x, End Q e U x
  closed : ∀ (p : Relabel Q Q), p.send e=e →
    ∀ {A B C T D Z a b c t d z},
      Parameter Q e i A a → Parameter Q e i B b → Parameter Q e i C c →
      Parameter Q e i T t → Parameter Q e i D d → Parameter Q e i Z z →
      (∀ j, Mark Q e j → ∃ u v w r s y, A j u ∧ B j v ∧ C j w ∧ T j r ∧ D j s ∧ Z j y ∧
        Slice Q e f u v (p.send w) r s y) →
      Slice Q e f a b (p.send c) t d z

theorem TableLimits.graph (p : ReciprocalPanel Q e f i) (l : TableLimits Q e f i) :
    GraphClosed Q e i := by
  obtain ⟨_,m,r,pr⟩ := p.toPanel
  obtain ⟨o,ho⟩ := r.origin
  have one : Parameter Q e i (fun _ a => a=e) e :=
    .inr ⟨.inr rfl,fun _ _ _ => Iff.rfl⟩
  have zero : Parameter Q e i (fun _ a => a=o) o :=
    .inr ⟨.inl ho,fun _ _ _ => Iff.rfl⟩
  refine ⟨l.finish,?_,?_,?_⟩
  · intro U V W x y z ux vy wz each
    have final : Slice Q e f x y e e y z := by
      apply l.closed (identityRelabel Q) rfl (.inl ux) (.inl vy) one one (.inl vy) (.inl wz)
      intro j mj
      obtain ⟨a,b,c,u,v,w,add⟩ := each j mj
      exact ⟨a,b,e,e,b,c,u,v,rfl,rfl,v,w,p.slice.mpr
        ⟨m.conj_unit r,m.times_one r add.2.1,(p.plus_iff _ _ _).mp add⟩⟩
    exact (p.plus_iff _ _ _).mpr (p.slice.mp final).2.2
  · intro U V W x y z ux vy wz each
    obtain ⟨g,ge,_,star⟩ := m.conj_map r
    have final : Slice Q e f o x (g.send y) y z z := by
      apply l.closed g ge zero (.inl ux) (.inl vy) (.inl vy) (.inl wz) (.inl wz)
      intro j mj
      obtain ⟨a,b,c,u,v,w,mul⟩ := each j mj
      obtain ⟨_,conj⟩ := m.conjugate_exists r mul.2.1
      exact ⟨o,a,b,b,c,c,rfl,u,v,v,w,w,p.slice.mpr
        ⟨(star conj).symm ▸ m.conj_involutive r pr p.no_box conj,
          (p.times_iff _ _ _).mp mul,m.commute ho (m.plus_zero mul.2.2.1 ho)⟩⟩
    exact (p.times_iff _ _ _).mpr (p.slice.mp final).2.1
  · intro U V x y ux vy each
    have final : Slice Q e f o e x y y y := by
      apply l.closed (identityRelabel Q) rfl zero one (.inl ux) (.inl vy) (.inl vy) (.inl vy)
      intro j mj
      obtain ⟨a,b,u,v,star⟩ := each j mj
      exact ⟨o,e,a,b,b,b,rfl,rfl,u,v,v,v,p.slice.mpr
        ⟨(p.star_iff _ _).mp star,m.one_times star.2.1,m.commute ho (m.plus_zero star.2.1 ho)⟩⟩
    exact (p.star_iff _ _).mpr (p.slice.mp final).1

#print axioms Parameter
#print axioms TableLimits
#print axioms TableLimits.graph
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow
