import NativePolarApproximation
import NativePolarSaturation

/-! A proposed labeling needs to carry only the Gaussian edges and
their limits. Exclusion of rectangles supplies the reverse implication.
The two isolated-origin checks are independent of that exclusion. -/
set_option genInjectivity false
set_option maxHeartbeats 1800000
namespace Concise.NativeIncidenceDiagram
open NativeSelection NativeCompletedScalarAlgebra
open NativeRelationSelection (orthogonal)
open NativeCauchyScalars (Sequence ofSequence embed sequenceConstant sequenceAdd sequenceMul sequenceStar)
variable {X : Type} {Q : X → X → Prop} {p : Vec 2 → X}

/-- Incidence of the representatives is an exact equality at every index. -/
theorem polar_closed : PolarPassage (@orthogonal 2) := by
  intro a b c d h
  let f := sequenceAdd (sequenceConstant 1)
    (sequenceAdd (sequenceMul a (sequenceStar c)) (sequenceMul b (sequenceStar d)))
  unfold orthogonal
  rw [overlap_two]
  change ofSequence f=ofSequence (sequenceConstant 0)
  apply NativeCauchyScalars.ofSequence_eq_of_values_eq
  funext n
  have hn := h n
  unfold orthogonal at hn
  rw [overlap_two] at hn
  exact NativeCauchyScalars.embed_injective (show embed (f.values n)=embed 0 from hn)

structure PolarLimits (Q : X → X → Prop) (p : Vec 2 → X) : Prop where
  edges : GaussianEdges (fun x y => Q (p x) (p y))
  passage : PolarPassage (fun x y => Q (p x) (p y))
  noBox : ¬ Box Q
  column : ∀ x, ¬ Q x (p (zeroVec 2))
  row : ∀ y, ¬ Q (p (zeroVec 2)) y

theorem PolarLimits.carries (h : PolarLimits Q p) (x y : Vec 2) :
    orthogonal x y → Q (p x) (p y) :=
  polar_extend h.edges h.passage x y

def PolarLimits.relabel (h : PolarLimits Q p)
    (inject : ∀ {x y}, p x=p y → x=y) (cover : ∀ z, ∃ x, p x=z) :
    Relabel (@orthogonal 2) Q where
  send := p
  inj := inject
  onto := cover
  respects := fun x y => (saturated p inject h.noBox h.column h.row h.carries x y).symm

theorem Relabel.polarLimits (l : Relabel (@orthogonal 2) Q) : PolarLimits Q l.send := by
  refine ⟨fun _ _ _ _ => (l.respects _ _).mp,?_,?_,?_,?_⟩
  · intro a b c d H
    exact (l.respects _ _).mp (polar_closed a b c d fun n => (l.respects _ _).mpr (H n))
  · exact fun h => (show ¬ 3≤2 by decide) ((box_iff 2).mp (l.box.mpr h))
  · intro z h
    obtain ⟨x,rfl⟩ := l.onto z
    have hx := (l.respects x _).mpr h
    unfold orthogonal at hx
    rw [← NativeReturnObservations.overlap_star,overlap_zero,star_zero] at hx
    exact zero_ne_one (by grind only)
  · intro z h
    obtain ⟨y,rfl⟩ := l.onto z
    have hy := (l.respects _ y).mpr h
    unfold orthogonal at hy
    rw [overlap_zero] at hy
    exact zero_ne_one (by grind only)

theorem polar_limit_test (Q : X → X → Prop) (p : Vec 2 → X) :
    (∃ l : Relabel (@orthogonal 2) Q, l.send=p) ↔
      PolarLimits Q p ∧ (∀ {x y}, p x=p y → x=y) ∧ (∀ z, ∃ x, p x=z) := by
  constructor
  · rintro ⟨l,rfl⟩
    exact ⟨l.polarLimits,l.inj,l.onto⟩
  · rintro ⟨h,hi,ho⟩
    exact ⟨h.relabel hi ho,rfl⟩

#print axioms polar_closed
#print axioms PolarLimits.carries
#print axioms PolarLimits.relabel
#print axioms Relabel.polarLimits
#print axioms polar_limit_test
end Concise.NativeIncidenceDiagram
