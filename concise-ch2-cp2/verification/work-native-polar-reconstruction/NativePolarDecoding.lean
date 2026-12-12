import NativePolarLanguage
import NativePolarCodeEval
import NativePolarAxis

/-! Compare internal computations to the constructed completion. All
choices of integer codes for the same rational readings give the same
test. In particular the test does not require reduced fractions. -/
set_option genInjectivity false
set_option maxHeartbeats 2300000
namespace Concise.NativeIncidenceDiagram
open NativeCauchyScalarCompleteness (radius_positive radius_small)
open NativeCauchyScalars (Cauchy Sequence)
variable {X : Type} {Q : X → X → Prop} {e f i x y : X} {u : Nat → X}

theorem encoded_iff (q : GaussianCode) :
    Encoded Q e f i q x ↔ Written Q e f i q.value x := by
  unfold Encoded Written
  exact exists_congr fun t => and_congr (GaussianCode.eval_iff t q) Iff.rfl

theorem within_iff {q : GaussianCode} {ε : Rat} (h : q.value=NativeGaussianRational.ofRat ε) :
    Within Q e f i x y q ↔ Near Q e f i x y ε := by
  simp only [Within,Near,encoded_iff,h]

theorem tends_iff : Tends Q e f i u x ↔ Approaches Q e f i u x := by
  constructor
  · intro h ε he
    obtain ⟨q,hq⟩ := GaussianCode.onto (NativeGaussianRational.ofRat ε)
    obtain ⟨N,hN⟩ := h q (q.positive_iff.mpr ⟨ε,he,hq⟩)
    exact ⟨N,fun n hn => (hN n hn).imp id (within_iff hq).mp⟩
  · intro h q hp
    obtain ⟨ε,he,hq⟩ := q.positive_iff.mp hp
    obtain ⟨N,hN⟩ := h ε he
    exact ⟨N,fun n hn => (hN n hn).imp id (within_iff hq).mpr⟩

theorem coded_iff (c : Nat → GaussianCode) :
    CodedCauchy c ↔ Cauchy (fun n => (c n).value) := by
  constructor
  · intro h ε he
    obtain ⟨k,hk⟩ := radius_small _ he
    obtain ⟨N,hN⟩ := h k
    refine ⟨N,fun m n hm hn => ?_⟩
    have hm' := (GaussianCode.near_iff _ _ _).mp (hN m n hm hn)
    have hk' := hk k (Nat.le_refl _)
    grind only
  · intro h k
    obtain ⟨N,hN⟩ := h _ (radius_positive k)
    exact ⟨N,fun m n hm hn => (GaussianCode.near_iff _ _ _).mpr (hN m n hm hn)⟩

theorem drawings_iff : Drawings Q e f i u ↔ ∃ a, Stream Q e f i a u := by
  constructor
  · rintro ⟨c,hc,hu⟩
    exact ⟨⟨_,(coded_iff c).mp hc⟩,fun n => (encoded_iff _).mp (hu n)⟩
  · rintro ⟨a,ha⟩
    let c n := Classical.choose (GaussianCode.onto (a.values n))
    have hc (n) : (c n).value=a.values n := Classical.choose_spec (GaussianCode.onto _)
    refine ⟨c,(coded_iff c).mpr ?_,fun n => (encoded_iff _).mpr ?_⟩
    · simp only [hc]
      exact a.cauchy
    · rw [hc]
      exact ha n

theorem drawsTo_iff : DrawsTo Q e f i u x ↔ ∃ a, Arrives Q e f i a u x := by
  rw [DrawsTo,drawings_iff,tends_iff]
  exact ⟨fun ⟨⟨a,h⟩,k⟩ => ⟨a,h,k⟩,fun ⟨a,h,k⟩ => ⟨⟨a,h⟩,k⟩⟩

theorem Arrives.drawsTo {a : Sequence} (h : Arrives Q e f i a u x) :
    DrawsTo Q e f i u x := drawsTo_iff.mpr ⟨_,h⟩

theorem preserved_iff (T : X → X → X → Prop) :
    Preserved Q e f i T ↔ GraphClosed Q e f i T := by
  constructor
  · intro h _ _ _ _ _ _ _ _ _ hx hy hz
    exact h hx.drawsTo hy.drawsTo hz.drawsTo
  · intro h _ _ _ _ _ _ hx hy hz
    obtain ⟨_,ha⟩ := drawsTo_iff.mp hx
    obtain ⟨_,hb⟩ := drawsTo_iff.mp hy
    obtain ⟨_,hc⟩ := drawsTo_iff.mp hz
    exact h ha hb hc

theorem limits_iff : DrawingLimits Q e f i ↔ AxisLimits Q e f i := by
  constructor
  · intro h
    refine ⟨?_,?_,?_,(preserved_iff _).mp h.plus,(preserved_iff _).mp h.times,?_⟩
    · intro a u hu
      obtain ⟨x,hx⟩ := h.complete (drawings_iff.mpr ⟨a,hu⟩)
      exact ⟨x,tends_iff.mp hx⟩
    · intro a u x y hx hy
      exact h.unique hx.drawsTo (tends_iff.mpr hy)
    · intro x hx
      obtain ⟨u,hu⟩ := h.dense x hx
      obtain ⟨a,ha⟩ := drawsTo_iff.mp hu
      exact ⟨a,u,ha⟩
    · intro a b u v x y hx hy
      exact h.conjugate hx.drawsTo hy.drawsTo
  · intro h
    refine ⟨?_,?_,?_,(preserved_iff _).mpr h.plus,(preserved_iff _).mpr h.times,?_⟩
    · intro u hu
      obtain ⟨a,ha⟩ := drawings_iff.mp hu
      obtain ⟨x,hx⟩ := h.complete ha
      exact ⟨x,tends_iff.mpr hx⟩
    · intro u x y hx hy
      obtain ⟨a,ha⟩ := drawsTo_iff.mp hx
      exact h.unique ha (tends_iff.mp hy)
    · intro x hx
      obtain ⟨a,u,hu⟩ := h.dense x hx
      exact ⟨u,hu.drawsTo⟩
    · intro u v x y hx hy
      obtain ⟨a,ha⟩ := drawsTo_iff.mp hx
      obtain ⟨b,hb⟩ := drawsTo_iff.mp hy
      exact h.conjugate ha hb

#print axioms limits_iff
end Concise.NativeIncidenceDiagram
