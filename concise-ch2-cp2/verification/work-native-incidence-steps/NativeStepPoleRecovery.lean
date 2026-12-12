import NativeStepPoleSlides

/-! A test on chords that admit projection leaves the output at the
pole unspecified. A single incidence in the observation forces that
missing output, even if the incidence is at an unrelated pair. -/
set_option genInjectivity false
set_option maxHeartbeats 2500000
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (ChartMap Origin Radial Opposite)
open NativeCompletedScalarAlgebra
variable {X : Type} {Q : X → X → Prop} {k : X → X → X} {s : Bool}

def OpenChords (Q : X → X → Prop) (e f : X) (s : Bool) (k : X → X → X) :=
  ∀ t, Radial Q e t → ¬ Q t e → ∃ p x y, PolarChord Q e f t p ∧
    SampleAt Q e f s t x ∧ SampleAt Q e f s p y ∧
    Opposite Q e f (k x e) (k y e) ∧
    (SecantTriangle Q e f s t p (k x e) ∨ SecantTriangle Q e f s p t (k y e))

variable (C : ChartMap Q)

private theorem triangle_nonzero (t : Scalar) (ht : 1+t≠0) {z : X}
    (h : SecantTriangle Q C.E C.F s (C.axisPoint t) (C.axisPoint (mate t)) z) :
    ¬ Origin Q z := by
  have hv : (1+t)^3≠0 := by
    rw [show (1+t)^3=(1+t)*(1+t)*(1+t) by grind only,ne_eq,mul_eq_zero_iff,mul_eq_zero_iff]
    exact fun h => h.elim (fun g => g.elim ht ht) ht
  rw [(secant_triangle_iff C s t ht z).mp h,C.origin,C.axis_eq]
  cases s
  · exact NativeCauchyScalarInverse.inverse_nonzero _ hv
  · exact hv

private theorem flip_twice (s : Bool) (t : Scalar) : oriented s (oriented s t)=t := by
  cases s
  · change - -t=t
    grind only
  · rfl

namespace OpenChords
variable (h : OpenChords Q C.E C.F s k)
include h

/-- Before determining a pole, each noncollapsed chord gives two
different outputs and the first output cannot be the origin. -/
theorem separated (t : Scalar) (ht : 1+t≠0) :
    ¬ Origin Q (k (C.axisPoint (oriented s t)) C.E) ∧
    k (C.axisPoint (oriented s t)) C.E ≠ k (C.axisPoint (oriented s (mate t))) C.E := by
  have hx : ¬ Q (C.axisPoint t) C.E := by
    rw [ChartMap.axisPoint,ChartMap.E,C.incident,star_one,star_zero]
    exact fun hz => ht (by grind only)
  obtain ⟨p,x,y,hp,ha,hb,ho,tri⟩ := h _ (C.on_axis t) hx
  obtain rfl := (polar_chord_iff C _ _).mp hp
  obtain rfl := (sample_at_iff C _ _ _).mp ha
  obtain rfl := (sample_at_iff C _ _ _).mp hb
  have hn : ¬ Origin Q (k (C.axisPoint (oriented s t)) C.E) := by
    rcases tri with g|g
    · exact triangle_nonzero C _ ht g
    · intro hz
      rw [(C.origin _).mp hz] at ho
      have hm : 1+mate t≠0 := by unfold mate; grind only
      have he := triangle_nonzero C (mate t) (s:=s)
        (z:=k (C.axisPoint (oriented s (mate t))) C.E) hm
      rw [show mate (mate t)=t by unfold mate; grind only] at he
      apply he g
      exact (C.origin _).mpr (((C.opposite _ _).mp ho).trans
        ((C.axis_eq _ _).mpr (by grind only)))
  exact ⟨hn,fun he => hn ((self_opposite C _).mp (he.symm ▸ ho))⟩

variable (a : AxialSlides Q C.E C.F k)
include a

/-- A constant row cannot have an incident partner. Such a partner
would allow us to sample both ends of the chord starting at zero. -/
theorem constant_origin {x : X} (hc : ConstantRow k x) : Origin Q x := by
  intro y hy
  obtain ⟨u,v,rfl⟩ := C.exists_xy x
  obtain ⟨p,q,rfl⟩ := C.exists_xy y
  have hq := (C.incident _ _ _ _).mp hy
  have hz : 1+(0 : Scalar)≠0 := fun he => zero_ne_one (by grind only)
  apply (h.separated C 0 hz).2
  have hf : oriented s 0=0 := by
    cases s
    · change -(0 : Scalar)=0
      grind only
    · rfl
  have equal (c d : Scalar) (hi : u*star c+v*star d=oriented s (mate 0)) :
      k (C.axisPoint (oriented s 0)) C.E=k (C.axisPoint (oriented s (mate 0))) C.E := by
    have eq := hc (C.xy 0 0) (C.xy c d)
    rw [a.reduce C,a.reduce C,hi,star_zero,show u*0+v*0=0 by grind only] at eq
    rw [hf]
    exact eq
  cases s
  · apply equal (-(p+p)) (-(q+q))
    rw [star_neg,star_neg,star_add,star_add]
    change _ = -mate 0
    unfold mate
    grind only
  · apply equal (p+p) (q+q)
    rw [star_add,star_add]
    change _ = mate 0
    unfold mate
    grind only

theorem recovered_pole {x y : X} (hr : Recovered k x y) :
    Origin Q (k (C.axisPoint (oriented s (-1))) C.E) := by
  have hz := h.constant_origin C a hr
  obtain ⟨u,v,rfl⟩ := C.exists_xy x
  obtain ⟨p,q,rfl⟩ := C.exists_xy y
  rw [a.reduce C] at hz
  let t := oriented s (u*star p+v*star q)
  have hv : Origin Q (k (C.axisPoint (oriented s t)) C.E) := by
    unfold t
    rw [flip_twice]
    exact hz
  have he : 1+t=0 := Classical.byContradiction (fun hn => (h.separated C t hn).1 hv)
  rw [show (-1 : Scalar)=t by grind only]
  exact hv

theorem complete {x y : X} (hi : Incidence k x y) : AxisSecants Q C.E C.F s k := by
  have hpole : Origin Q (k (C.axisPoint (oriented s (-1))) C.E) := by
    rcases hi with ⟨_,hr⟩|⟨_,z,_,hr⟩ <;> exact h.recovered_pole C a hr
  intro z hz
  by_cases hp : Q z C.E
  · obtain ⟨t,rfl⟩ := (C.axis _).mp hz
    have hc := (chord_collapses C t).mpr hp
    have ht := (C.incident t 0 1 0).mp hp
    rw [star_one,star_zero] at ht
    have hs := (sample_at_iff C s t _).mpr rfl
    refine ⟨_,_,_,hc,hs,hs,(self_opposite C _).mpr ?_,fun hn => False.elim (hn rfl)⟩
    rwa [show t= -1 by grind only]
  · obtain ⟨p,u,v,hc,hu,hv,ho,g⟩ := h z hz hp
    exact ⟨p,u,v,hc,hu,hv,ho,fun _ => g⟩

end OpenChords

theorem AxisSecants.open_chords (h : AxisSecants Q C.E C.F s k) : OpenChords Q C.E C.F s k := by
  intro z hz hn
  obtain ⟨t,rfl⟩ := (C.axis _).mp hz
  obtain ⟨p,x,y,hp,hx,hy,ho,g⟩ := h _ hz
  exact ⟨p,x,y,hp,hx,hy,ho,g (fun he => hn ((chord_collapses C _).mp (he.symm ▸ hp)))⟩

#print axioms OpenChords
#print axioms OpenChords.separated
#print axioms OpenChords.constant_origin
#print axioms OpenChords.recovered_pole
#print axioms OpenChords.complete
#print axioms AxisSecants.open_chords
end Concise.NativeIncidenceDiagram
