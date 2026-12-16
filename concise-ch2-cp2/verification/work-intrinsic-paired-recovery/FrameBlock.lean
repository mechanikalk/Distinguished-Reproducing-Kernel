import FramePair

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 20000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.EventFrame
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast
variable {F X : Type} [Fld F] {G : X → X → F} {q : X → X} {u v x y : X} {a b c t : F}

/-- Replace the generating displacement v with the actual image q u.
    Do not divide by the length of u. -/
theorem block_formula (her : ∀ x y, (G x y)† = G y x) (gen : Generated G q u v)
    (shift : G u v + -G v u=t) (x y : X) :
    G u u * G (q x) y =
      G x u * G (q u) y + -(G x (q u) * G u y) +
      t*(G u u * G x y + -(three * G x u * G u y)) := by
  have transpose : G x (q u) = -G (q x) u := by rw [pair_transpose her gen x u,neg_neg]
  rw [transpose]
  subst t
  rw [gen,gen,gen]
  fring [three]

theorem shift_row (her : ∀ x y, (G x y)† = G y x) (gen : Generated G q u v)
    (iso : ∀ x y, G (q x) (q y)=G x y)
    (nz : G u u ≠ 𝟘) (shift : G u v + -G v u=t) (nt : t≠𝟘) (y : X) :
    G (q u) y=two*t*G u y := by
  have h0 := block_formula her gen shift (q u) y
  rw [event_square her gen iso,iso,shift_anchor gen,shift] at h0
  apply mul_cancel (mul_ne (mul_ne three_ne nt) nz)
  apply add_cancel (a:=G u u * -G u y)
  calc
    _ = (two*t*G u u * G (q u) y + -(G u u * G u y) +
        t*(G u u * G (q u) y + -(three * (two*t*G u u) * G u y))) +
        (three*t*G u u)*(two*t*G u y) := by fring [three,two]
    _ = _ := congrArg (fun z => z + (three*t*G u u)*(two*t*G u y)) h0.symm

theorem shift_value (her : ∀ x y, (G x y)† = G y x) (gen : Generated G q u v)
    (iso : ∀ x y, G (q x) (q y)=G x y)
    (nz : G u u ≠ 𝟘) (shift : G u v + -G v u=t) (nt : t≠𝟘) :
    (two*t)*(two*t) = -𝟙 := by
  have f := shift_row her gen iso nz shift nt
  have h0 := iso u u
  rw [f,← neg_neg (G u (q u)),←pair_transpose her gen u u,f] at h0
  apply mul_cancel nz
  calc
    _ = -(two*t * -(two*t*G u u)) := by fring
    _ = _ := by rw [h0,mul_neg,mul1]

#print axioms block_formula
#print axioms shift_row
#print axioms shift_value
end Concise.FieldModel.EventFrame
