import PrimeTransportDigits

/-!
# The chord and tangent formula on canonical finite projective representatives

The formulas take the two digits out of the first component of [z : 1].
Only canonical encodings of points are in the domain of the group law.
No behavior on malformed representatives is needed.
-/
set_option exponentiation.threshold 400
noncomputable section
namespace CompactDualSpectrum.Transport

open CompactDualSpectrum.GridComparison
open CompactDualSpectrum.GridComparison.P256
open WeierstrassCurve.Affine

local instance : Fact pR.Prime := ⟨p256_field_prime⟩
local instance : Fact (1 < (3 : ℕ)^324) := ⟨by decide⟩

abbrev Digits := Fin 2 → DigitRing

def unpack (v : Digits) : Option (F × F) :=
  if v 1 = 0 then none else some (↑((v 0).val % pR), ↑((v 0).val / pR))

def pack : Option (F × F) → Digits
  | none => ![1,0]
  | some (x,y) => ![↑(x.val+pR*y.val),1]

def coordinates : E.Point → Option (F × F)
  | .zero => none
  | .some x y _ => some (x,y)

theorem unpack_digits (P : E.Point) : unpack (p256Digits P) = coordinates P := by
  rcases P with _ | ⟨x,y,h⟩
  · exact if_pos (show p256Digits 0 1 = 0 from rfl)
  · unfold unpack
    rw [if_neg (show p256Digits (.some x y h) 1 ≠ 0 from one_ne_zero),
      p256Digits_read, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.val_lt,
      Nat.add_mul_div_left _ _ (NeZero.pos pR), Nat.div_eq_of_lt x.val_lt, zero_add,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rfl

theorem pack_coordinates (P : E.Point) : pack (coordinates P) = p256Digits P := by
  cases P <;> rfl

def chord : Option (F × F) → Option (F × F) → Option (F × F)
  | none, Q => Q
  | P, none => P
  | some (x,y), some (u,v) =>
      if x = u ∧ y = E.negY u v then none else
        let s := E.slope x u y v
        some (E.addX x u s, E.addY x u y s)

theorem chord_formula (P Q : E.Point) :
    chord (coordinates P) (coordinates Q) = coordinates (P+Q) := by
  rcases P with _ | ⟨x,y,h⟩ <;> rcases Q with _ | ⟨u,v,g⟩
  · rfl
  · rfl
  · rfl
  · by_cases he : x = u ∧ y = E.negY u v
    · rw [Point.add_of_Y_eq he.1 he.2, coordinates, coordinates, chord, if_pos he]
      rfl
    · rw [Point.add_some he, coordinates, coordinates, chord, if_neg he]
      rfl

/-- An explicit formula on canonical vectors, with no use of the inverse of an equivalence. -/
def digitAdd (v w : Digits) := pack (chord (unpack v) (unpack w))

theorem digitAdd_formula (P Q : E.Point) :
    digitAdd (p256Digits P) (p256Digits Q) = p256Digits (P+Q) := by
  rw [digitAdd, unpack_digits, unpack_digits, chord_formula, pack_coordinates]

theorem digitAdd_is_law (v w : Set.range p256Digits) :
    letI := law p256Digits p256Digits_injective
    digitAdd v.val w.val = (v+w).val := by
  letI := law p256Digits p256Digits_injective
  let e := transportEquiv p256Digits p256Digits_injective
  obtain ⟨P,rfl⟩ := e.surjective v
  obtain ⟨Q,rfl⟩ := e.surjective w
  rw [← map_add]
  exact digitAdd_formula P Q

#print axioms unpack_digits
#print axioms chord_formula
#print axioms digitAdd_formula
#print axioms digitAdd_is_law

end CompactDualSpectrum.Transport
