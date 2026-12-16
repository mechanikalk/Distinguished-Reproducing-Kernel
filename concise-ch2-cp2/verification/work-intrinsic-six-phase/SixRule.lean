import SixSum

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.ClaudeModel.SixPhase
open Fld RingFast
variable {F : Type} [Fld F] {z r s : F}

/-- Positivity is witnessed by six evaluations grouped into three antipodal pairs. -/
def sample (z r s : F) (N : F → (P3 F → F) → F) (g : P3 F → F) :=
  avg z r s (fun e => N e g)

theorem positive_sample (z r s : F) {N : F → (P3 F → F) → F} (q : ∀ e, PosComb (N e)) :
    PosComb (sample z r s N) :=
  PosComb.add (PosComb.scale r (.add (q 𝟙) (q (-𝟙))))
    (PosComb.scale s (.add (.add (q z) (q (-z))) (.add (q z†) (q (-z†)))))

theorem avg_eq (z r s : F) {f g : F → F} (ok : ∀ e, f e = g e) :
    avg z r s f = avg z r s g := by
  unfold avg
  rw [ok,ok,ok,ok,ok,ok]

theorem support (unit : z*z† = 𝟙)
    (N : F → (P3 F → F) → F) (f g : P3 F → F)
    (ok : ∀ e, e*e† = 𝟙 → N e f = N e g) :
    sample z r s N f = sample z r s N g := by
  have neg (x : F) (p : x*x† = 𝟙) : -x*(-x)† = 𝟙 := by
    rw [cjN,neg_mul,mul_neg,neg_neg,p]
  have one : (𝟙 : F)*𝟙† = 𝟙 := by rw [cj1,mul1]
  have star : z†*z†† = 𝟙 := by rw [cjJ,mulC,unit]
  unfold sample avg
  dsimp only
  rw [ok _ one,ok _ (neg _ one),ok _ unit,ok _ (neg _ unit),ok _ star,ok _ (neg _ star)]

theorem avg_add (z r s : F) (f g : F → F) :
    avg z r s (fun e => f e + g e) = avg z r s f + avg z r s g := by
  unfold avg
  xring

theorem avg_left (z r s a : F) (f : F → F) :
    avg z r s (fun e => a * f e) = a * avg z r s f := by
  unfold avg
  xring

theorem avg_right (z r s a : F) (f : F → F) :
    avg z r s (fun e => f e * a) = avg z r s f * a := by
  unfold avg
  xring

theorem avg_const (mass : r*r† + (s*s† + s*s†) = two) (z a : F) :
    avg z r s (fun _ => a) = four * a := by
  have b : avg z r s (fun _ => a) = (r*r† + (s*s† + s*s†)) * (two*a) := by
    unfold avg
    xring [two]
  rw [b,mass,← mulA]
  rfl

theorem collect (mass : r*r† + (s*s† + s*s†) = two) (z : F)
    (C Q R : F → F) (m n w : F) :
    avg z r s (fun e => four * (C e + (nine * (Q e * m) + (nine * (R e * n) + w)))) =
      four * (avg z r s C + (nine * (avg z r s Q * m) +
        (nine * (avg z r s R * n) + four * w))) := by
  rw [avg_left z r s four,avg_add z r s C,avg_add,avg_add,
      avg_left z r s nine,avg_left z r s nine,avg_right z r s m Q,avg_right z r s n R,
      avg_const mass]

#print axioms sample
#print axioms positive_sample
#print axioms avg_eq
#print axioms support
#print axioms avg_add
#print axioms avg_left
#print axioms avg_right
#print axioms avg_const
#print axioms collect
end Concise.ClaudeModel.SixPhase
