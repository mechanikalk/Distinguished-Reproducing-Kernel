import NativeReplayOutput

/-! Both orders of every noncollapsed triangle can agree while the
common value on the polar locus is arbitrary. The opposite requirement
on the collapsed chord removes exactly this freedom in the example. -/
set_option genInjectivity false
set_option maxHeartbeats 2500000
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (ChartMap Origin Opposite Radial)
open NativeCompletedScalarAlgebra
variable {X : Type} {Q : X → X → Prop}

def OffPoleSecants (Q : X → X → Prop) (e f : X) (sign : Bool) (k : X → X → X) :=
  ∀ t p x y, Radial Q e t → PolarChord Q e f t p →
    SampleAt Q e f sign t x → SampleAt Q e f sign p y → t≠p →
    Opposite Q e f (k x e) (k y e) ∧
    SecantTriangle Q e f sign t p (k x e) ∧ SecantTriangle Q e f sign p t (k y e)

private theorem reorient_twice (sign : Bool) (a : Scalar) :
    oriented sign (oriented sign a)=a := by
  cases sign
  · change - -a=a
    grind only
  · rfl

theorem secant_pole_control (C : ChartMap Q) (sign : Bool) (v : X) :
    ∃ k, Slides Q k ∧ OffPoleSecants Q C.E C.F sign k ∧
      (∀ a b c d, Q (C.xy (oriented sign a) (oriented sign b)) (C.xy c d) →
        k (C.xy a b) (C.xy c d)=v) ∧ (SecantReadout Q C.E C.F sign k ↔ Origin Q v) := by
  classical
  obtain ⟨g,hg,_⟩ := readout_of_frame (asRelabel C) (chart_frame C) sign
  have hc := (secant_readout_iff (asRelabel C) (chart_frame C) sign g).mpr
    (fun x y => (hg x y _).mpr rfl)
  let patch := fun z => if Origin Q z then v else z
  let k := fun x y => patch (g x y)
  have hpole (a b c d : Scalar)
      (h : Q (C.xy (oriented sign a) (oriented sign b)) (C.xy c d)) :
      k (C.xy a b) (C.xy c d)=v :=
    if_pos ((secant_pole_iff C hc _ _ _ _).mpr h)
  have hz : oriented sign 0=0 := by
    cases sign
    · change -(0 : Scalar)=0
      grind only
    · rfl
  have pole (a : Scalar) :
      Q (C.xy (oriented sign (oriented sign a)) (oriented sign 0)) (C.xy 1 0) ↔ 1+a=0 := by
    rw [C.incident,reorient_twice,hz,star_one,star_zero]
    constructor <;> intro h <;> grind only
  have agree (a : Scalar) (ha : 1+a≠0) :
      k (C.axisPoint (oriented sign a)) C.E=C.axisPoint (secantValue sign a) := by
    have ho : ¬ Origin Q (g (C.axisPoint (oriented sign a)) C.E) :=
      fun h => ha ((pole a).mp ((secant_pole_iff C hc _ _ _ _).mp h))
    exact (if_neg ho).trans ((axis_secants_iff C _ _).mp hc.2 a)
  refine ⟨k,?_,?_,hpole,?_⟩
  · intro d x y h
    exact ⟨congrArg patch (hc.1 _ _ _ h).1,congrArg patch (hc.1 _ _ _ h).2⟩
  · intro t p x y ht hp hx hy hn
    obtain ⟨a,rfl⟩ := (C.axis _).mp ht
    obtain rfl := (polar_chord_iff C _ _).mp hp
    obtain rfl := (sample_at_iff C _ _ _).mp hx
    obtain rfl := (sample_at_iff C _ _ _).mp hy
    have ha : 1+a≠0 := fun he => hn (congrArg C.axisPoint (by unfold mate; grind only))
    have hm : 1+mate a≠0 := by unfold mate; grind only
    refine ⟨?_,(secant_triangle_iff C _ _ ha _).mpr (agree a ha),?_⟩
    · rw [agree a ha,agree (mate a) hm,secant_mate]
      exact (C.opposite _ _).mpr rfl
    · have he := (secant_triangle_iff C _ _ hm _).mpr (agree (mate a) hm)
      rwa [show mate (mate a)=a by unfold mate; grind only] at he
  · constructor
    · intro hk
      have he := hpole (oriented sign (-1)) 0 1 0 ((pole _).mpr (by grind only))
      exact he ▸ (hk.2.pole C (-1) (by grind only))
    · intro hv
      have hf : k=g := by
        funext x y
        change patch (g x y)=g x y
        unfold patch
        split
        · next h => exact ((C.origin _).mp hv).trans ((C.origin _).mp h).symm
        · rfl
      exact hf.symm ▸ hc

#print axioms OffPoleSecants
#print axioms secant_pole_control
end Concise.NativeIncidenceDiagram
