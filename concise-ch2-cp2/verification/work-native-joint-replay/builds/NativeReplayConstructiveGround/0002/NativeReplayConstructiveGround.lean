import NativeReplayConstructive

/-! Translate the point input to the earlier drawing input. A rapid
sequence already witnesses a drawing. This direction avoids selecting
a new sequence or choosing a family of witnesses. -/
set_option genInjectivity false
namespace Concise.NativeIncidenceDiagram
variable {X : Type} {Q : X → X → Prop} {e f i : X}

namespace CodeAgreement
variable (c : CodeAgreement Q e f)
include c

theorem rapid_agreement (i : X) (u : Nat → X) :
    PointRapid Q e f i u ↔ Rapid Q e f i u := by
  constructor
  · rintro ⟨a,h,g⟩
    exact ⟨a,fun n => (c.encoded _ _ _).mp (h n),fun n r s hr hs =>
      (c.near _ _ _).mp (g n r s ((c.le n r).mpr hr) ((c.le n s).mpr hs))⟩
  · rintro ⟨a,h,g⟩
    exact ⟨a,fun n => (c.encoded _ _ _).mpr (h n),fun n r s hr hs =>
      (c.near _ _ _).mpr (g n r s ((c.le n r).mp hr) ((c.le n s).mp hs))⟩

theorem arrival_agreement (i : X) (u : Nat → X) (x : X) :
    PointRapidTo Q e f i u x ↔ RapidTo Q e f i u x :=
  and_congr (c.rapid_agreement i u) (c.tends i u x)

theorem graph_agreement (i : X) (T : X → X → X → Prop) :
    PointGraph Q e f i T ↔ RapidGraph Q e f i T :=
  ⟨fun h _ _ _ _ _ _ a b d => h ((c.arrival_agreement _ _ _).mpr a)
    ((c.arrival_agreement _ _ _).mpr b) ((c.arrival_agreement _ _ _).mpr d),
   fun h _ _ _ _ _ _ a b d => h ((c.arrival_agreement _ _ _).mp a)
    ((c.arrival_agreement _ _ _).mp b) ((c.arrival_agreement _ _ _).mp d)⟩

theorem drawing_tests (h : PointTests Q e f i) :
    RapidTests Q e f i ∧ MeetsEdges Q e f i := by
  have reach (x : X) : PointReached Q e f i x → Reached Q e f i x := by
    rintro ⟨u,hu⟩
    exact ⟨u,((c.arrival_agreement _ _ _).mp hu).drawsTo⟩
  refine ⟨⟨?_,(c.graph_agreement _ _).mp h.plus,(c.graph_agreement _ _).mp h.times,?_⟩,
    fun x y hx hy he => (h.hit x y hx hy he).imp (reach x) (reach y)⟩
  · intro u hu
    obtain ⟨x,hx⟩ := h.finish ((c.rapid_agreement _ _).mpr hu)
    exact ⟨x,(c.tends _ _ _).mp hx⟩
  · intro u v x y hu hv
    exact h.conjugate ((c.arrival_agreement _ _ _).mpr hu) ((c.arrival_agreement _ _ _).mpr hv)

end CodeAgreement

theorem PointGround.to_ground (h : PointGround Q e f i) : Ground Q e f i := by
  obtain ⟨r,hits⟩ := h.code_arithmetic.drawing_tests h.limits
  exact ⟨h.noBox,h.grid,h.finite,r,hits⟩

theorem PointPair.to_chords {k j : X → X → X} (h : PointPair k j) : FromChords k j := by
  obtain ⟨e,f,i,g,s⟩ := h
  exact ⟨e,f,i,g.to_ground,s⟩

#print axioms CodeAgreement.rapid_agreement
#print axioms CodeAgreement.arrival_agreement
#print axioms CodeAgreement.graph_agreement
#print axioms CodeAgreement.drawing_tests
#print axioms PointGround.to_ground
#print axioms PointPair.to_chords
end Concise.NativeIncidenceDiagram
