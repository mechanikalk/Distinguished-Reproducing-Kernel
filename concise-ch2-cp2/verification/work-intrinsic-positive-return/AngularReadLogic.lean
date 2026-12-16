import AngularReadAll

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.AngularRead
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast ClaudeModel.SixPhase
variable {F : Type} [Fld F] {S : F → Prop} {L : (F → F) → F} {a b c d x y z : F}

/-- Construct coefficients without turning pointwise existence in Prop
    into a global choice function. -/
theorem relation (p : Sampled S L) (h : Angular L) (u : ∀ z, S z → z*z† = 𝟙)
    (common : ∀ y, S y → (y*y)*(y*y) = (x*x)*(x*x)) (R : F → F → Prop)
    (value : ∀ y, S y → ∃ v, ∀ w, R y w ↔ w = v) :
    ∃ a b c d : F, ∀ z, S z → R z (a + b*z + c*(z*z) + d*cu z) := by
  have combine : ∃ a b c d : F, ∀ z, S z → ∀ w, R z w →
      a + b*z + c*(z*z) + d*cu z =
        w*L (fun y => 𝟙 + z*y† + (z*z)*(y†*y†) + cu z*cu y†) := by
    refine p (fun A => ∃ a b c d : F, ∀ z, S z → ∀ w, R z w →
      a + b*z + c*(z*z) + d*cu z =
        w*A (fun y => 𝟙 + z*y† + (z*z)*(y†*y†) + cu z*cu y†)) ?_ ?_ ?_
    · intro y sy
      obtain ⟨v,hv⟩ := value y sy
      refine ⟨v,v*y†,v*(y†*y†),v*cu y†,?_⟩
      intro z sz w hw
      have eq : y = z → v = w := by
        intro e
        rw [←e] at hw
        exact ((hv w).mp hw).symm
      refine Eq.trans ?_ (diagonal (u y sy) ((common z sz).trans (common y sy).symm) eq)
      xring
    · rintro A B ⟨a,b,c,d,e⟩ ⟨i,j,k,l,g⟩
      refine ⟨a+i,b+j,c+k,d+l,?_⟩
      intro z sz w hw
      dsimp only
      refine Eq.trans (b:=(a + b*z + c*(z*z) + d*cu z) + (i + j*z + k*(z*z) + l*cu z)) ?_ ?_
      · xring
      rw [e z sz w hw,g z sz w hw]
      xring
    · rintro t _ A ⟨a,b,c,d,e⟩
      refine ⟨t*a,t*b,t*c,t*d,?_⟩
      intro z sz w hw
      dsimp only
      refine Eq.trans (b:=t*(a + b*z + c*(z*z) + d*cu z)) ?_ ?_
      · xring
      rw [e z sz w hw]
      xring
  obtain ⟨a,b,c,d,e⟩ := combine
  let k := inv (four : F)
  have ik : four*k = 𝟙 := mulI (mul_ne two_ne two_ne)
  refine ⟨k*a,k*b,k*c,k*d,?_⟩
  intro z sz
  obtain ⟨w,hw⟩ := value z sz
  apply (hw _).mpr
  calc
    _ = (a + b*z + c*(z*z) + d*cu z)*k := by xring
    _ = w*(four*k) := by rw [e z sz w ((hw w).mpr rfl),mass p h]; xring
    _ = w := by rw [ik,mul1]

/-- No excluded middle is imported. Each predicate comes with local
    decisions only for the sampled directions. -/
theorem predicates (p : Sampled S L) (h : Angular L) (u : ∀ z, S z → z*z† = 𝟙)
    (common : ∀ y, S y → (y*y)*(y*y) = (x*x)*(x*x))
    (P : F → Prop) (decideHere : ∀ z, S z → P z ∨ ¬ P z) :
    ∃ a b c d : F, ∀ z, S z →
      (P z → a + b*z + c*(z*z) + d*cu z = 𝟙) ∧
      (¬ P z → a + b*z + c*(z*z) + d*cu z = 𝟘) := by
  apply relation p h u common (fun z w => (P z → w = 𝟙) ∧ (¬ P z → w = 𝟘))
  intro y sy
  rcases decideHere y sy with e|n
  · exact ⟨𝟙,fun _ => ⟨fun a => a.1 e,fun r => ⟨fun _ => r,fun k => (k e).elim⟩⟩⟩
  exact ⟨𝟘,fun _ => ⟨fun a => a.2 n,fun r => ⟨fun k => (n k).elim,fun _ => r⟩⟩⟩

#print axioms relation
#print axioms predicates
end Concise.FieldModel.AngularRead
