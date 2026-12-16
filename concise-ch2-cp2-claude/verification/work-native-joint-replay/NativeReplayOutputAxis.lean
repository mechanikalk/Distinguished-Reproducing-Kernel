import NativeReplayOutputTriangle

/-! At the pole no projection is performed. The collapsed chord
forces the output to be its own opposite, hence the origin. Away
from that point either orientation computes both endpoint values. -/
set_option genInjectivity false
set_option maxHeartbeats 2600000
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (ChartMap Opposite Origin)
open NativeCompletedScalarAlgebra
variable {X : Type} {Q : X → X → Prop} {k : X → X → X} (C : ChartMap Q)

def oriented (sign : Bool) (t : Scalar) : Scalar := if sign then t else -t

theorem sample_at_iff (sign : Bool) (t : Scalar) (x : X) :
    SampleAt Q C.E C.F sign (C.axisPoint t) x ↔ x=C.axisPoint (oriented sign t) := by
  cases sign
  · exact C.opposite t x
  · exact Iff.rfl

theorem secant_mate (sign : Bool) (t : Scalar) :
    secantValue sign (mate t)= -secantValue sign t := by
  have he : ((1+mate t)^3 : Scalar)= -((1+t)^3 : Scalar) := by unfold mate; grind only
  cases sign
  · change ((1+mate t)^3 : Scalar)⁻¹= -((1+t)^3 : Scalar)⁻¹
    rw [he,Lean.Grind.Field.inv_neg]
  · exact he

theorem self_opposite (z : X) : Opposite Q C.E C.F z z ↔ Origin Q z := by
  constructor
  · intro h
    obtain ⟨a,rfl⟩ := (C.axis _).mp h.choose_spec.2.2.choose_spec.choose_spec.1.1
    have ha := (C.axis_eq _ _).mp ((C.opposite _ _).mp h)
    exact (C.origin _).mpr ((C.axis_eq _ _).mpr (by grind only))
  · intro h
    rw [(C.origin _).mp h]
    exact (C.opposite _ _).mpr ((C.axis_eq _ _).mpr (by grind only))

theorem AxisSecants.pole {sign : Bool} (h : AxisSecants Q C.E C.F sign k)
    (t : Scalar) (h₀ : 1+t=0) : Origin Q (k (C.axisPoint (oriented sign t)) C.E) := by
  obtain ⟨p,x,y,hp,hx,hy,ho,_⟩ := h _ (C.on_axis t)
  obtain rfl := (polar_chord_iff C _ _).mp hp
  rw [show mate t=t by unfold mate; grind only] at hy
  rw [(sample_at_iff C _ _ _).mp hx,(sample_at_iff C _ _ _).mp hy] at ho
  exact (self_opposite C _).mp ho

theorem axis_secants_iff (sign : Bool) (k : X → X → X) :
    AxisSecants Q C.E C.F sign k ↔
      ∀ t, k (C.axisPoint (oriented sign t)) C.E=C.axisPoint (secantValue sign t) := by
  constructor
  · intro h t
    by_cases h₀ : 1+t=0
    · have hp := (C.origin _).mp (h.pole C t h₀)
      have hz : secantValue sign t=0 := by
        have hm := secant_mate sign t
        rw [show mate t=t by unfold mate; grind only] at hm
        grind only
      rw [hz]
      exact hp
    obtain ⟨p,x,y,hp,hx,hy,ho,ht⟩ := h _ (C.on_axis t)
    obtain rfl := (polar_chord_iff C _ _).mp hp
    obtain rfl := (sample_at_iff C _ _ _).mp hx
    obtain rfl := (sample_at_iff C _ _ _).mp hy
    have hn : C.axisPoint t≠C.axisPoint (mate t) := by
      rw [ne_eq,C.axis_eq]
      unfold mate
      grind only
    rcases ht hn with ha|hb
    · exact (secant_triangle_iff C _ _ h₀ _).mp ha
    · have hm : 1+mate t≠0 := by unfold mate; grind only
      have hl := secant_triangle_iff C sign (mate t) hm (k (C.axisPoint (oriented sign (mate t))) C.E)
      rw [show mate (mate t)=t by unfold mate; grind only,secant_mate] at hl
      rw [hl.mp hb] at ho
      obtain ⟨r,hr⟩ := (C.axis _).mp ho.choose_spec.2.2.choose_spec.choose_spec.1.1
      rw [hr] at ho ⊢
      have hs := (C.axis_eq _ _).mp ((C.opposite _ _).mp ho)
      exact (C.axis_eq _ _).mpr (by grind only)
  · intro h z hz
    obtain ⟨t,rfl⟩ := (C.axis _).mp hz
    refine ⟨_,_,_,(polar_chord_iff C _ _).mpr rfl,(sample_at_iff C _ _ _).mpr rfl,
      (sample_at_iff C _ _ _).mpr rfl,?_,?_⟩
    · rw [h,h,secant_mate]
      exact (C.opposite _ _).mpr rfl
    · intro hn
      have h₀ : 1+t≠0 := fun he => hn (congrArg C.axisPoint (by unfold mate; grind only))
      exact .inl ((secant_triangle_iff C _ _ h₀ _).mpr (h _))

#print axioms self_opposite
#print axioms AxisSecants.pole
#print axioms axis_secants_iff
end Concise.NativeIncidenceDiagram
