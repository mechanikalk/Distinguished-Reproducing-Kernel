import FrameSpan

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 20000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.EventFrame
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast
variable {F X : Type} [Fld F] {G : X → X → F} {q : X → X} {u v x y : X} {a b c t : F}

open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {K : X → X → X → Prop} {e f o : X}

open NativeIncidencePlane (Origin Radial Same)
variable {P : X → X → Prop} {k w z : X}

/-- A pencil tests all scalar multiples, including its initial point. -/
theorem pencil_forward (sym : ∀ {x y}, P x y → P y x)
    (cell : ∀ x y, P x y ↔ G x y= -𝟙)
    (span : RowSpan G) (same : Same P k x y) : G k x=G k y := by
  apply contact_scalar
  intro t
  obtain ⟨w,rad,hit⟩ : ∃ w, Radial P k w ∧ ∀ z, G w z=t*G k z := by
    rcases Fld.dec t 𝟙 with one|ne
    · exact ⟨k,.inl rfl,fun z => by rw [one,one_mul]⟩
    obtain ⟨w,row⟩ := row_multiples span k t
    refine ⟨w,.inr ?_,row⟩
    rintro ⟨z,l,r⟩
    have eq := (cell _ _).mp r
    rw [row,(cell _ _).mp l] at eq
    exact ne (neg_inj (by rw [mul_neg,mul1] at eq; exact eq))
  rw [←hit,←hit y]
  exact (cell _ _).symm.trans (Iff.trans ⟨fun h => sym ((same _ rad).mp (sym h)),
    fun h => sym ((same _ rad).mpr (sym h))⟩ (cell _ _))

theorem pencil_backward (sym : ∀ {x y}, P x y → P y x)
    (cell : ∀ x y, P x y ↔ G x y= -𝟙)
    (her : ∀ x y, (G x y)† = G y x) (span : RowSpan G)
    (live : ¬ Origin P k) (eq : G k x=G k y) : Same P k x y := by
  intro w rwk
  have same : G x w=G y w := by
    have sameK : G x k=G y k := by rw [←her k x,←her k y,eq]
    rcases rwk with rfl|no
    · exact sameK
    rcases Fld.dec (G x w) (G y w) with h0|diff
    · exact h0
    exfalso
    obtain ⟨p,pr⟩ := span x y 𝟙 (-𝟙)
    have pk : G p k=𝟘 := by rw [pr,sameK,one_mul,neg_mul,one_mul,addN]
    have pw : G p w≠𝟘 := by
      intro z
      rw [pr,one_mul,neg_mul,one_mul] at z
      exact diff (neg_inj (neg_unique z)).symm
    apply live
    intro a ka
    obtain ⟨t,read⟩ := row_target pw (-𝟙 + -G a w)
    obtain ⟨b,br⟩ := span p a t 𝟙
    apply no
    refine ⟨b,sym ((cell b k).mpr ?_),sym ((cell b w).mpr ?_)⟩
    · rw [br,pk,mul_zero,zero_add,one_mul,(cell _ _).mp (sym ka)]
    rw [br,read,one_mul,addA,neg_add,add0]
  exact (cell _ _).trans ((iff_of_eq (congrArg (fun d => d= -𝟙) same)).trans (cell _ _).symm)

#print axioms pencil_forward
#print axioms pencil_backward
end Concise.FieldModel.EventFrame
