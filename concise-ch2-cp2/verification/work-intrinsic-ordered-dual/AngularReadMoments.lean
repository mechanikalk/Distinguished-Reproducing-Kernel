import TurnAdjoint
import GrowthModel

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.AngularRead
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast ClaudeModel.SixPhase
variable {F : Type} [Fld F] {S : F → Prop} {L : (F → F) → F} {a b c d x y z : F}

/-- Finite sums of evaluations on S with conjugation-fixed weights.
    No bound on the length, sign, repetitions, or inclusion of unused nodes. -/
def Sampled (S : F → Prop) (L : (F → F) → F) : Prop :=
  ∀ P : ((F → F) → F) → Prop,
    (∀ z, S z → P (fun f => f z)) →
    (∀ B C, P B → P C → P (fun f => B f + C f)) →
    (∀ t : F, t† = t → ∀ B, P B → P (fun f => t * B f)) → P L

theorem separate (p : Sampled S L) (f g : F → F) (ne : L f ≠ L g) :
    ∃ z, S z ∧ f z ≠ g z := by
  refine p (fun A => A f ≠ A g → ∃ z, S z ∧ f z ≠ g z)
    (fun z h d => ⟨z,h,d⟩) ?_ ?_ ne
  · intro B C b c d
    rcases Fld.dec (B f) (B g) with e|u
    · exact c fun k => d (by dsimp only; rw [e,k])
    exact b u
  · intro t _ B b d
    exact b fun e => d (congrArg (fun x : F => t*x) e)

theorem agree (p : Sampled S L) (f g : F → F) (e : ∀ z, S z → f z = g z) :
    L f = L g := by
  rcases Fld.dec (L f) (L g) with eq|ne
  · exact eq
  obtain ⟨z,h,d⟩ := separate p f g ne
  exact (d (e z h)).elim

theorem plus (p : Sampled S L) (f g : F → F) :
    L (fun z => f z + g z) = L f + L g := by
  refine p (fun A => A (fun z => f z + g z) = A f + A g) (fun _ _ => rfl) ?_ ?_
  · intro B C b c
    dsimp only
    rw [b,c]
    xring
  · intro t _ B b
    dsimp only
    rw [b]
    xring

theorem scale (p : Sampled S L) (a : F) (f : F → F) :
    L (fun z => a * f z) = a * L f := by
  refine p (fun A => A (fun z => a * f z) = a * A f) (fun _ _ => rfl) ?_ ?_
  · intro B C b c
    dsimp only
    rw [b,c]
    xring
  · intro t _ B b
    dsimp only
    rw [b]
    xring

theorem star (p : Sampled S L) (f : F → F) :
    L (fun z => (f z)†) = (L f)† := by
  refine p (fun A => A (fun z => (f z)†) = (A f)†) (fun _ _ => rfl) ?_ ?_
  · intro B C b c
    dsimp only
    rw [b,c,cjA]
  · intro t h B b
    dsimp only
    rw [b,cjM,h]

/-- The cubic test recovers the first three moments for arbitrary support. -/
theorem moments (p : Sampled S L) (h : Angular L) :
    (∀ t, L (fun _ => t) = t*four) ∧ L (fun z => z) = 𝟘 ∧
      L (fun z => z*z) = 𝟘 ∧ L cu = 𝟘 := by
  have test (x y : F) : L (fun e => cu (x + e*y)) = four*cu x := by
    refine (agree p _ _ ?_).trans ((h 𝟙 x 𝟘 y).trans ?_)
    · intro z _
      xring [cu]
    xring [cu]
  have const (t : F) : L (fun _ => t) = t*four := by
    refine (agree p _ (fun z => t*cu (𝟙 + z*𝟘)) ?_).trans ?_
    · intro z _
      xring [cu]
    rw [scale p,test]
    xring [cu]
  have mc : L cu = 𝟘 := by
    refine (agree p _ _ ?_).trans ((test 𝟘 𝟙).trans ?_)
    · intro z _
      xring [cu]
    xring [cu]
  refine ⟨const,?_,?_,mc⟩
  · apply mul_cancel six_ne
    calc
      _ = L (fun z => six*z) := (scale p six (fun z => z)).symm
      _ = L (fun z => cu (𝟙+z*𝟙) + (-𝟙)*cu (𝟙+z*(-𝟙)) + (-two)*cu z) := by
        apply agree p
        intro z _
        xring [cu,six,two,three]
      _ = _ := by
        rw [plus p,plus p,scale p,scale p,test,test,mc]
        xring
  · apply mul_cancel six_ne
    calc
      _ = L (fun z => six*(z*z)) := (scale p six (fun z => z*z)).symm
      _ = L (fun z => cu (𝟙+z*𝟙) + cu (𝟙+z*(-𝟙)) + (-two)) := by
        apply agree p
        intro z _
        xring [cu,six,two,three]
      _ = _ := by
        rw [plus p,plus p,test,test,const]
        xring [cu,two]

#print axioms Sampled
#print axioms separate
#print axioms agree
#print axioms plus
#print axioms scale
#print axioms star
#print axioms moments
end Concise.FieldModel.AngularRead
