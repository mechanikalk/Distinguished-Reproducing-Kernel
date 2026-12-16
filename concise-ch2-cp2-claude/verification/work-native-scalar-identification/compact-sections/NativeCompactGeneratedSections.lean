import NativeCompactInterpolation
import NativeCompactSectionPositive

/-! The section carrier is the actual finite native row presentations modulo
equality of kernel response. Its group, scalar action and positive reproducing
pairing are derived. No ambient section module or inner product is supplied. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
namespace Concise.NativeCompactGeneratedSections
open NativeCompactSectionCore NativeCompactInterpolation
open NativeGaussianRational (Scalar)
open NativeDatumPointGeometry (Point scalarOps)

def response (rows : List Row) : Point → Scalar :=
  NativeJointGenericSentence.rowsSection (Index := Unit) scalarOps true rows

def rowSetoid : Setoid (List Row) where
  r a b := response a = response b
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h k => h.trans k⟩

def Section := Quotient rowSetoid
def ofRows (rows : List Row) : Section := Quotient.mk _ rows

theorem equivalent_iff_coefficients (a b : List Row) :
    rowSetoid.r a b ↔ rowCoefficients a = rowCoefficients b :=
  rows_equal_iff_coefficients a b

def coordinates : Section → Vector := Quotient.lift rowCoefficients
  (fun a b h => (equivalent_iff_coefficients a b).mp h)

def evaluate : Section → Point → Scalar := Quotient.lift response (fun _ _ h => h)

theorem coordinates_ofRows (a : List Row) : coordinates (ofRows a) = rowCoefficients a := rfl
theorem evaluate_ofRows (a : List Row) : evaluate (ofRows a) = response a := rfl

theorem coordinates_injective (a b : Section) (h : coordinates a = coordinates b) : a = b := by
  induction a using Quotient.inductionOn with
  | h a =>
    induction b using Quotient.inductionOn with
    | h b => exact Quotient.sound ((equivalent_iff_coefficients a b).mpr h)

theorem evaluate_coordinates (a : Section) : evaluate a = synthesis (coordinates a) := by
  induction a using Quotient.inductionOn with
  | h a => exact funext (rows_expansion a)

theorem rowCoefficients_append (a b : List Row) :
    rowCoefficients (a ++ b) = vectorAdd (rowCoefficients a) (rowCoefficients b) := by
  induction a with
  | nil =>
    funext i
    change rowCoefficients b i = 0 + rowCoefficients b i
    grind
  | cons row rows ih =>
    rw [List.cons_append, rowCoefficients, ih]
    funext i
    change row.1 * kernelCoefficients row.2 i + (rowCoefficients rows i + rowCoefficients b i) =
      (row.1 * kernelCoefficients row.2 i + rowCoefficients rows i) + rowCoefficients b i
    grind

def scaleRows (a : Scalar) (rows : List Row) : List Row := rows.map (fun row => (a * row.1, row.2))

theorem rowCoefficients_scale (a : Scalar) (rows : List Row) :
    rowCoefficients (scaleRows a rows) = vectorScale a (rowCoefficients rows) := by
  induction rows with
  | nil =>
    funext i
    change 0 = a * 0
    grind
  | cons row rows ih =>
    change vectorAdd (vectorScale (a * row.1) (kernelCoefficients row.2))
      (rowCoefficients (scaleRows a rows)) = _
    rw [ih]
    funext i
    change (a * row.1) * kernelCoefficients row.2 i + a * rowCoefficients rows i =
      a * (row.1 * kernelCoefficients row.2 i + rowCoefficients rows i)
    grind

def zero : Section := ofRows []

def add : Section → Section → Section := Quotient.lift₂ (fun a b => ofRows (a ++ b))
  (fun a b c d h k => Quotient.sound ((equivalent_iff_coefficients _ _).mpr (by
    rw [rowCoefficients_append, rowCoefficients_append,
      (equivalent_iff_coefficients a c).mp h, (equivalent_iff_coefficients b d).mp k])))

def scale (a : Scalar) : Section → Section := Quotient.lift (fun rows => ofRows (scaleRows a rows))
  (fun b c h => Quotient.sound ((equivalent_iff_coefficients _ _).mpr (by
    rw [rowCoefficients_scale, rowCoefficients_scale, (equivalent_iff_coefficients b c).mp h])))

def neg (a : Section) : Section := scale (-1) a

theorem coordinates_zero : coordinates zero = vectorZero := rfl

theorem coordinates_add (a b : Section) :
    coordinates (add a b) = vectorAdd (coordinates a) (coordinates b) :=
  Quotient.inductionOn₂ a b (fun a b => rowCoefficients_append a b)

theorem coordinates_scale (c : Scalar) (a : Section) :
    coordinates (scale c a) = vectorScale c (coordinates a) :=
  Quotient.inductionOn a (fun a => rowCoefficients_scale c a)

theorem add_assoc (a b c : Section) : add (add a b) c = add a (add b c) := by
  apply coordinates_injective
  simp only [coordinates_add]
  funext i
  change (coordinates a i + coordinates b i) + coordinates c i =
    coordinates a i + (coordinates b i + coordinates c i)
  grind

theorem add_comm (a b : Section) : add a b = add b a := by
  apply coordinates_injective
  simp only [coordinates_add]
  funext i
  change coordinates a i + coordinates b i = coordinates b i + coordinates a i
  grind

theorem zero_add (a : Section) : add zero a = a := by
  apply coordinates_injective
  rw [coordinates_add, coordinates_zero]
  funext i
  change 0 + coordinates a i = coordinates a i
  grind

theorem neg_add (a : Section) : add (neg a) a = zero := by
  apply coordinates_injective
  rw [coordinates_add, neg, coordinates_scale, coordinates_zero]
  funext i
  change (-1) * coordinates a i + coordinates a i = 0
  grind

def pointGroup : NativeJointOperatorScalarsCore.PointGroup Section where
  zero := zero
  add := add
  neg := neg
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  neg_add := neg_add

theorem scale_one (a : Section) : scale 1 a = a := by
  apply coordinates_injective
  rw [coordinates_scale]
  funext i
  change 1 * coordinates a i = coordinates a i
  grind

theorem scale_mul (s t : Scalar) (a : Section) : scale (s*t) a = scale s (scale t a) := by
  apply coordinates_injective
  simp only [coordinates_scale]
  funext i
  change (s*t) * coordinates a i = s * (t * coordinates a i)
  grind

theorem scale_add_scalar (s t : Scalar) (a : Section) : scale (s+t) a = add (scale s a) (scale t a) := by
  apply coordinates_injective
  simp only [coordinates_scale, coordinates_add]
  funext i
  change (s+t) * coordinates a i = s * coordinates a i + t * coordinates a i
  grind

theorem scale_add (s : Scalar) (a b : Section) : scale s (add a b) = add (scale s a) (scale s b) := by
  apply coordinates_injective
  simp only [coordinates_scale, coordinates_add]
  funext i
  change s * (coordinates a i + coordinates b i) = s * coordinates a i + s * coordinates b i
  grind

def pairing (a b : Section) : Scalar :=
  NativeCompactSectionPairing.pairing (coordinates a) (coordinates b)

def coherent (w : Point) : Section := ofRows [(1,w)]

theorem coordinates_coherent (w : Point) : coordinates (coherent w) = kernelCoefficients w := by
  funext i
  change 1 * kernelCoefficients w i + 0 = kernelCoefficients w i
  grind

theorem reproducing (w : Point) (a : Section) : pairing (coherent w) a = evaluate a w := by
  unfold pairing
  rw [coordinates_coherent, NativeCompactSectionPairing.reproducing, evaluate_coordinates]

theorem kernel_gram (z w : Point) : pairing (coherent z) (coherent w) =
    NativeJointGenericSentence.kernel (Index := Unit) scalarOps true z w := by
  unfold pairing
  rw [coordinates_coherent, coordinates_coherent, NativeCompactSectionPairing.kernel_gram]

theorem positive_definite (a : Section) (h : pairing a a = 0) : a = zero := by
  apply coordinates_injective
  exact NativeCompactSectionPositive.pairing_positive_definite (coordinates a) h

theorem pairing_add_left (a b c : Section) :
    pairing (add a b) c = pairing a c + pairing b c := by
  unfold pairing
  rw [coordinates_add, NativeCompactSectionPairing.pairing_add_left]

theorem pairing_scale_left (s : Scalar) (a b : Section) :
    pairing (scale s a) b = NativeGaussianRational.star s * pairing a b := by
  unfold pairing
  rw [coordinates_scale, NativeCompactSectionPairing.pairing_scale_left]

theorem pairing_zero_left (a : Section) : pairing zero a = 0 := by
  simp only [pairing, coordinates_zero, NativeCompactSectionPairing.pairing,
    sum10, vectorZero, NativeGaussianScalarAlgebra.star_zero]
  grind

theorem ofRows_cons (row : Row) (rows : List Row) :
    ofRows (row :: rows) = add (scale row.1 (coherent row.2)) (ofRows rows) := by
  apply coordinates_injective
  rw [coordinates_add, coordinates_scale, coordinates_coherent]
  rfl

/-- Reproduction on the actual kernel generators uniquely determines any
left-sesquilinear candidate pairing on this generated carrier. These conditions
are used only for uniqueness; the pairing itself was constructed above. -/
theorem pairing_unique (B : Section → Section → Scalar)
    (hadd : ∀ a b c, B (add a b) c = B a c + B b c)
    (hscale : ∀ s a b, B (scale s a) b = NativeGaussianRational.star s * B a b)
    (hreproduce : ∀ w a, B (coherent w) a = evaluate a w) : B = pairing := by
  have hz : ∀ a, B zero a = 0 := by
    intro a
    have h := hadd zero zero a
    rw [zero_add] at h
    grind
  funext a b
  induction a using Quotient.inductionOn with
  | h rows =>
    induction rows with
    | nil => exact (hz b).trans (pairing_zero_left b).symm
    | cons row rows ih =>
      change B (ofRows rows) b = pairing (ofRows rows) b at ih
      change B (ofRows (row :: rows)) b = pairing (ofRows (row :: rows)) b
      rw [ofRows_cons, hadd, hscale, hreproduce, pairing_add_left,
        pairing_scale_left, reproducing, ih]

end Concise.NativeCompactGeneratedSections
