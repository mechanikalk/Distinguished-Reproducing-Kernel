import NativePositiveNull

/-! A compact self-incidence exhibits a vanishing sum of three
squared norms with last coordinate the unit. Conversely division by
any nonzero last coordinate detects self-incidence. -/
set_option genInjectivity false
set_option maxHeartbeats 2200000
namespace Concise.NativeIncidenceDiagram.LocalBook
open NativeIncidencePlane (Origin Pairing Plus)
variable {X : Type} {Q : X → X → Prop} {e f i : X}

def TripleDefinite (Q : X → X → Prop) (e f : X) :=
  ∀ a b c u v w j o, NormGraph Q e f a u → NormGraph Q e f b v → NormGraph Q e f c w →
    Plus Q e f u v j → Plus Q e f j w o → Origin Q o → Origin Q a ∧ Origin Q b ∧ Origin Q c

theorem Three.no_loop_iff_triple (h : Three Q e f i) :
    (∀ x, ¬ Q x x) ↔ TripleDefinite Q e f := by
  refine ⟨fun clean _ _ _ _ _ _ _ _ => h.three_norm_zero clean,?_⟩
  intro definite x loop
  obtain ⟨_,p,r,s,_⟩ := h.ground
  obtain ⟨j,hj⟩ := p.pairing_exists r s x x
  obtain ⟨o,ho,opp⟩ := (h.edge_pairing hj).mp loop
  obtain ⟨a,b,c,d,A,B,u,v,g,l,ca,cb,ma,mb,sum⟩ := hj
  obtain ⟨rfl,rfl⟩ := p.point_labels r g l
  have ee : NormGraph Q e f e e := ⟨_,p.conj_unit r,p.times_one r (.inl rfl)⟩
  have zero := definite a b e u v e j o ⟨A,ca,h.drawing_comm ma⟩
    ⟨B,cb,h.drawing_comm mb⟩ ee sum (p.commute ho opp) ho
  exact p.unit_from_reflection r zero.2.2

theorem Three.triple_iff_compact (h : Three Q e f i) :
    TripleDefinite Q e f ↔ ∀ x y, MetricDomain Q e f true x y :=
  h.no_loop_iff_triple.symm.trans h.no_loop_iff_compact

#print axioms TripleDefinite
#print axioms Three.no_loop_iff_triple
#print axioms Three.triple_iff_compact
end Concise.NativeIncidenceDiagram.LocalBook
