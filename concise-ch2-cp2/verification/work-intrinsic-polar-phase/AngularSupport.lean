import AngularReadCases

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.AngularRead
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast ClaudeModel.SixPhase
variable {F : Type} [Fld F] {S : F → Prop} {L : (F → F) → F} {a b c d x y z : F}

variable {A : (Pt F → F) → F}

theorem enlarge {R : F → Prop} (p : Sampled S L) (sub : ∀ z, S z → R z) :
    Sampled R L :=
  fun P pt add sc => p P (fun t st => pt t (sub t st)) add sc

/-- Extract the live support along an arbitrary observation of a positive
    chart sum. Duplicate locations and zero weight branches need no tests.
    Agreement of functionals is pointwise, without function extensionality. -/
theorem live_support (pos : Design.Positive A) (U : Pt F → F) :
    (∀ f : F → F, A (fun v => f (U v)) = 𝟘) ∨
    ∃ (S : F → Prop) (M : (F → F) → F), Sampled S M ∧
      (∀ f, M f = A (fun v => f (U v))) ∧
      ∀ g : F → F, ∃ a : F, M (fun z => g z*(g z)†) = a*a† ∧
        (a = 𝟘 → ∀ z, S z → g z = 𝟘) := by
  refine pos (fun B =>
    (∀ f : F → F, B (fun v => f (U v)) = 𝟘) ∨
    ∃ (S : F → Prop) (M : (F → F) → F), Sampled S M ∧
      (∀ f, M f = B (fun v => f (U v))) ∧
      ∀ g : F → F, ∃ a : F, M (fun z => g z*(g z)†) = a*a† ∧
        (a = 𝟘 → ∀ z, S z → g z = 𝟘)) ?_ ?_ ?_
  · intro v
    exact .inr ⟨fun z => z = U v,fun f => f (U v),
      fun _ pt _ _ => pt _ rfl,fun _ => rfl,
      fun g => ⟨g (U v),rfl,fun e _ eq => (congrArg g eq).trans e⟩⟩
  · intro B C b c
    rcases b with zero|⟨S,M,p,eq,test⟩
    · rcases c with null|⟨T,N,q,e,t⟩
      · left
        intro f
        dsimp only
        rw [zero f,null f,add0]
      right
      refine ⟨T,N,q,?_,t⟩
      intro f
      dsimp only
      rw [zero f,zero_add,e]
    rcases c with null|⟨T,N,q,e,t⟩
    · right
      refine ⟨S,M,p,?_,test⟩
      intro f
      dsimp only
      rw [null f,add0,eq]
    right
    let R := fun z => S z ∨ T z
    have m : Sampled R M := enlarge p (fun _ hz => .inl hz)
    have n : Sampled R N := enlarge q (fun _ hz => .inr hz)
    refine ⟨R,fun f => M f + N f,fun P pt add sc => add _ _ (m P pt add sc) (n P pt add sc),?_,?_⟩
    · intro f
      dsimp only
      rw [eq,e]
    intro g
    obtain ⟨a,ma,za⟩ := test g
    obtain ⟨b,nb,zb⟩ := t g
    obtain ⟨d,dd⟩ := Fld.pyth a b
    change d*d† = a*a† + b*b† at dd
    refine ⟨d,?_,?_⟩
    · dsimp only
      rw [ma,nb,dd]
    intro zd z sz
    rw [zd,zero_mul] at dd
    obtain ⟨aa,bb⟩ := Fld.aniso a b dd.symm
    exact Or.elim sz (za aa z) (zb bb z)
  intro a B b
  rcases Fld.dec a 𝟘 with z|nz
  · left
    intro f
    dsimp only
    rw [z,zero_mul,zero_mul]
  rcases b with zero|⟨S,M,p,eq,test⟩
  · left
    intro f
    dsimp only
    rw [zero f,mul_zero]
  have fixed : (a*a†)† = a*a† := by rw [cjM,cjJ,mulC]
  refine .inr ⟨S,fun f => a*a†*M f,
    fun P pt add sc => sc _ fixed _ (p P pt add sc),?_,?_⟩
  · intro f
    dsimp only
    rw [eq]
  intro g
  obtain ⟨r,norm,van⟩ := test g
  refine ⟨a*r,?_,fun e => van (mul_cancel nz (e.trans (mul_zero a).symm))⟩
  dsimp only
  rw [norm]
  xring

theorem positive_sample (pos : Design.Positive A) (U : Pt F → F)
    (h : Angular (fun f => A (fun v => f (U v)))) :
    ∃ S M, Sampled S M ∧ Angular M ∧ (∀ f, M f = A (fun v => f (U v))) ∧
      ∀ g : F → F, M (fun z => g z*(g z)†) = 𝟘 → ∀ z, S z → g z = 𝟘 := by
  rcases live_support pos U with zero|⟨S,M,p,e,t⟩
  · have mass : (four : F) = 𝟘 := by
      refine Eq.trans ?_ ((h 𝟙 𝟙 𝟘 𝟘).symm.trans (zero (fun z => cu (𝟙+z†*𝟘)*cu (𝟙+z*𝟘))))
      xring [cu]
    exact (mul_ne two_ne two_ne mass).elim
  refine ⟨S,M,p,uniform_transfer h e,e,?_⟩
  intro g norm
  obtain ⟨a,v,k⟩ := t g
  apply k
  have eq : a*a† + 𝟘*(𝟘 : F)† = 𝟘 := by rw [zero_mul,add0,←v,norm]
  exact (Fld.aniso a 𝟘 eq).1

#print axioms enlarge
#print axioms live_support
#print axioms positive_sample
end Concise.FieldModel.AngularRead
