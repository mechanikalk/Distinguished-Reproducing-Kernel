import ConstructedField

/-! In every finite stage of the Pythagorean tower the cone contains
no square root of two. A square belongs to the cone in any stage
containing its root. This suffices to exclude fourth roots in the union. -/
set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.FieldModel

def ConeGap (F : Type) [Base F] :=
  ∀ y : F, Base.pos y → y*y ≠ Base.one + Base.one

theorem rational_gap : ConeGap Rational.Q := by
  intro y _ h
  have q : (Base.one : Rational.Q) + Base.one = Rational.frac 2 0 1 (Nat.succ_pos 0) :=
    Rational.plus_pack Rational.Raw.one Rational.Raw.one
  exact Rational.Square.nonsquare (n:=2) (Nat.succ_pos 0)
    (fun _ _ hb => Rational.Square.irrational (k:=1) (by decide) (by decide) hb) y (h.trans q)

/-- The new coordinate of a square root of two must vanish if the
root lies in the cone. Its constant coefficient then gives an earlier root. -/
theorem quadratic_gap {F : Type} [Base F] (gap : ConeGap F) (x : F)
    (h : ∀ r : F, r*r ≠ Base.one + x*x) : ConeGap (Quadratic.Ext x h) := by
  rintro ⟨a,b⟩ hp sq
  have hr : a*a + (Base.one + x*x)*(b*b) = Base.one + Base.one :=
    congrArg Quadratic.Ext.re sq
  have hi : a*b + b*a = (Base.zero : F) + Base.zero := congrArg Quadratic.Ext.im sq
  rw [Base.add0] at hi
  have z : b = Base.zero := by
    cases Base.dec a Base.zero with
    | isTrue ha => exact hp.2 ha
    | isFalse ha =>
      apply Quadratic.factor_zero (Quadratic.mul_ne Quadratic.two_ne ha)
      exact Eq.trans (by bring_nf) hi
  rw [z, Base.mul_zero, Base.mul_zero, Base.add0] at hr
  exact gap a hp.1 hr

theorem request_gap (L : Level) (x : L.F) (gap : ConeGap L.F) :
    @ConeGap (request grow L x).target (request grow L x).base := by
  unfold request
  cases Roots.find (Base.one + x*x) with
  | inl _ => exact gap
  | inr h => exact quadratic_gap gap x h.down

theorem stage_gap (n : Nat) : ConeGap (stages grow rationalLevel n).L.F := by
  induction n with
  | zero => exact rational_gap
  | succ n ih =>
    let S := stages grow rationalLevel n
    exact request_gap S.L (S.read n) ih

open ClaudeModel.Fld

theorem no_fourth (y : Ground) : (y*y)*(y*y) ≠ 𝟙+𝟙 := by
  change closure.mul (closure.mul y y) (closure.mul y y) ≠ closure.add closure.one closure.one
  obtain ⟨n,a,rfl⟩ := closure.represent y
  rw [closure.at_mul, closure.at_mul, closure.one_at n, closure.at_add]
  exact fun eq => stage_gap n (a*a) (Base.pos_square a) (closure.at_inj n eq)

#print axioms ConeGap
#print axioms rational_gap
#print axioms quadratic_gap
#print axioms request_gap
#print axioms stage_gap
#print axioms no_fourth
end Concise.FieldModel
