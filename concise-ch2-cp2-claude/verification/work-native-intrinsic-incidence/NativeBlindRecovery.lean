import NativeUnmarkedBootstrap
import NativeNegativeRecovery

/-! Read the signs, incidence, frame and turn from two consecutive
point-valued outputs. The negative branch uses the total reciprocal
on the entire chart, including the pole at the first axis. -/
set_option genInjectivity false
set_option maxHeartbeats 2300000
namespace Concise.NativeIncidenceDiagram
open NativeRelationSelection (orthogonal)
open NativeCompletedScalarAlgebra (star_one star_zero)
variable {X I : Type} {Q : X → X → Prop} {e f : X}
variable {k j : X → X → X} {sign face : Bool}

def Negative (k : X → X → X) := ∃ a, Axis k a ∧ Recovered k a a

def Incidence (k : X → X → X) (x y : X) :=
  (¬ Negative k ∧ Recovered k x y) ∨ (Negative k ∧ NegativeIncidence k x y)

def Partner (k j : X → X → X) (f : X) :=
  ∃ a, Axis j a ∧ Reflect (Incidence k) a f

def RebuildTurn (k j : X → X → X) (x y : X) :=
  ∃ e f, Axis k e ∧ Partner k j f ∧ Turn (Incidence k) e f x y

def Rebuild (k j : X → X → X) (sign : Bool) (x y z : X) :=
  ∃ e f, Axis k e ∧ Partner k j f ∧ SignedVolume (Incidence k) e f sign x y z

variable (l : Relabel (@orthogonal 2) Q)
include l

theorem axis_any (h : Frame Q e f) (hk : Readout Q e f sign k) (a : X) :
    Axis k a ↔ a=e := by
  cases sign
  · exact negative_axis l h hk a
  · exact (recover l h hk).2 a

theorem negative_iff (h : Frame Q e f) (hk : Readout Q e f sign k) :
    Negative k ↔ sign=false := by
  have ha := axis_any l h hk
  obtain ⟨C,rfl,rfl⟩ := chart_of_frame l h
  cases sign
  · refine ⟨fun _ => rfl,fun _ => ⟨_,(ha _).mpr rfl,?_⟩⟩
    apply (negative_xy C hk 1 0 1 0).mpr
    rw [star_one,star_zero]
    grind only
  · constructor
    · rintro ⟨a,hx,hy⟩
      rw [(ha a).mp hx] at hy
      have hc := ((recover l h hk).1 _ _).mp hy
      change Q (C.xy 1 0) (C.xy 1 0) at hc
      rw [C.incident,star_one,star_zero] at hc
      exact False.elim (NativeCauchyScalars.two_ne_zero (by grind only))
    · intro hh
      cases hh

theorem blind (h : Frame Q e f) (hk : Readout Q e f sign k) :
    (Negative k ↔ sign=false) ∧ Incidence k=Q ∧ ∀ a, Axis k a ↔ a=e := by
  have hn := negative_iff l h hk
  refine ⟨hn,?_,axis_any l h hk⟩
  funext x y
  apply propext
  unfold Incidence
  rw [hn]
  cases sign
  · simp only [not_true_eq_false,false_and,false_or,true_and]
    exact negative_recovery l h hk x y
  · simp only [Bool.true_eq_false,not_false_eq_true,true_and,false_and,or_false]
    exact (recover l h hk).1 x y

variable {s t u : PointState X I}

theorem step_readout (hs : Step Q sign s k t) : Readout Q s.e s.f sign k := by
  obtain ⟨g,hg⟩ := readout_of_frame l hs.1 sign
  have eq (x y : X) := (hg.1 _ _ _).mp (hs.2.1 x y)
  exact ⟨fun x y z => by rw [eq]; exact hg.1 x y z,
    fun h x y => by rw [eq]; exact hg.2 h x y⟩

theorem blind_pair (hs : Step Q sign s k t) (ht : Step Q face t j u) :
    (Negative k ↔ sign=false) ∧ (Negative j ↔ face=false) ∧
    Incidence k=Q ∧ Incidence j=Q ∧ (∀ e, Axis k e ↔ e=s.e) ∧
    (∀ f, Partner k j f ↔ f=s.f) ∧
    (∀ x y, RebuildTurn k j x y ↔ Turn Q s.e s.f x y) ∧
    (∀ b x y z, Rebuild k j b x y z ↔ SignedVolume Q s.e s.f b x y z) := by
  obtain ⟨hn,hQ,he⟩ := blind l hs.1 (step_readout l hs)
  obtain ⟨hm,hR,ha⟩ := blind l ht.1 (step_readout l ht)
  have hf (b : X) : Partner k j b ↔ b=s.f := by
    unfold Partner
    rw [hQ]
    constructor
    · rintro ⟨a,h,hr⟩
      rw [(ha a).mp h] at hr
      exact (reflection_after_turn l hs.1 hs.2.2.1 b).mp hr
    · rintro rfl
      exact ⟨_,(ha _).mpr rfl,(reflection_after_turn l hs.1 hs.2.2.1 _).mpr rfl⟩
  refine ⟨hn,hm,hQ,hR,he,hf,?_,?_⟩
  · intro x y
    simp only [RebuildTurn,hQ,he,hf]
    constructor
    · rintro ⟨_,_,rfl,rfl,h⟩
      exact h
    · exact fun h => ⟨_,_,rfl,rfl,h⟩
  · intro b x y z
    simp only [Rebuild,hQ,he,hf]
    constructor
    · rintro ⟨_,_,rfl,rfl,h⟩
      exact h
    · exact fun h => ⟨_,_,rfl,rfl,h⟩

#print axioms Negative
#print axioms Incidence
#print axioms Rebuild
#print axioms blind
#print axioms blind_pair
end Concise.NativeIncidenceDiagram
