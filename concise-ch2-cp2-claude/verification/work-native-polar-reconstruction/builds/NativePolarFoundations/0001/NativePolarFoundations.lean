import NativePolarReturn
import NativePolarArithmetic

/-! Arithmetic, metric and operator laws are conclusions at each
instant. Two possible imaginary marks give the same point evolution.
Each later pair, with either choice of signs, satisfies the original
recognition statement again. -/
set_option genInjectivity false
set_option maxHeartbeats 2400000
namespace Concise.NativeIncidenceDiagram
open NativeRelationSelection (orthogonal)
open NativeJointOperatorScalarsCore (PointGroup QuarterTurn)
open NativeJointOperatorReflectionCore (Reflection)
open NativeIncidenceClaims (fullBits)
variable {X I : Type} {Q : X → X → Prop} {e f : X}

def PointLaws (Q : X → X → Prop) (e f : X) :=
  ∃ (G : PointGroup X) (J : QuarterTurn G) (K : Reflection G J),
    PolarOperators Q e f G J K ∧
    (∀ (H : PointGroup X) (U : QuarterTurn H) (V : Reflection H U),
      PolarOperators Q e f H U V → G=H ∧ (∀ x, J.act x=U.act x) ∧ ∀ x, K.act x=V.act x) ∧
    (∀ x y, ∃ t, Translate Q t x y ∧ ∀ u, Translate Q u x y → u=t) ∧
    ∀ t x, (∃ y, Translate Q t x y ∧ Translate Q (G.neg t) y x) ∧
      ∃ y, Translate Q (G.neg t) x y ∧ Translate Q t y x

def Foundations (Q : X → X → Prop) (e f : X) :=
  PointLaws Q e f ∧ ArithmeticLaws Q e f ∧ MetricLaws Q e f ∧
    ∃ i j, i≠j ∧ ∀ a, Calibrates Q e f a ↔ a=i ∨ a=j

theorem foundations (l : Relabel (@orthogonal 2) Q) (hf : Frame Q e f) :
    Foundations Q e f := by
  obtain ⟨G,J,K,p⟩ := polar_operators l hf
  exact ⟨⟨G,J,K,p,fun _ _ _ q => p.unique q,p.1.regular,p.1.two_sided⟩,
    polar_arithmetic l hf,polar_metric l hf,two_orientations l hf⟩

theorem Calibrates.foundations {i : X} (h : Calibrates Q e f i) (hb : ¬ Box Q) :
    Foundations Q e f := by
  obtain ⟨C,rfl,rfl,_⟩ := h.chart hb
  exact NativeIncidenceDiagram.foundations (asRelabel C) (chart_frame C)

variable {k j : X → X → X} {cells : I → X → X} {s t : Bool} {b : Nat → Bool}
  {p : Nat → PointState X I}

def Returns (Q : X → X → Prop) (p : Nat → PointState X I) (n : Nat) :=
  Foundations Q (p n).e (p n).f ∧
  p (n+4)=p n ∧ p (n+1)≠p n ∧ p (n+2)≠p n ∧ p (n+3)≠p n ∧
  ∀ a g, ∃ u v, Runs u v (p n).cell Q fullBits a g (fun m => p (n+m)) ∧
    Recognizes u v ∧ Incidence u=Q ∧ Incidence v=Q

theorem Runs.returns (h : Runs k j cells Q b s t p) (n : Nat) : Returns Q p n := by
  obtain ⟨l⟩ := (compatible_iff _).mp h.compatible
  have hb : b=fullBits := h.fits.decoded.2.2.1
  subst b
  obtain ⟨_,_,hs⟩ := h.2.2.2.2.2 n
  obtain ⟨he,h₁,h₂,h₃⟩ := h.period n
  exact ⟨foundations l hs.1,he,h₁,h₂,h₃,h.later n⟩

/-- The test and all properties on the right only use points, finite
syntax, sequences and the prescribed incidence operations. -/
theorem self_return (k j : X → X → X) (cells : I → X → X) :
    Recognizes k j ↔
    ∃ s t p, Runs k j cells (Incidence k) fullBits s t p ∧
      (∀ Q b a g q, Runs k j cells Q b a g q →
        Q=Incidence k ∧ b=fullBits ∧ a=s ∧ g=t ∧ q=p) ∧
      ∀ n, Returns (Incidence k) p n := by
  rw [recognition_solution k j cells]
  constructor
  · rintro ⟨s,t,p,h,hu⟩
    exact ⟨s,t,p,h,hu,h.returns⟩
  · rintro ⟨s,t,p,h,hu,_⟩
    exact ⟨s,t,p,h,hu⟩

#print axioms PointLaws
#print axioms Foundations
#print axioms Returns
#print axioms foundations
#print axioms self_return
end Concise.NativeIncidenceDiagram
