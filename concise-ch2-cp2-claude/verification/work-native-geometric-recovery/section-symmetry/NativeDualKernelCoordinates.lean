import NativeKernelCenterRecovery

/-! Read both faces at the same four positive Gaussian ball probes. Each
probe provides a pair of values. The resulting finite data recover the full
point uniquely. Consistency is an explicit fixed-point equation on samples. -/
noncomputable section
set_option genInjectivity false
namespace Concise.NativeDualKernelCoordinates
open NativeCompletedPointGeometry (Point Scalar)
open NativeKernelCenterRecovery
open NativeHyperbolicSectionCarrier (BallPoint)

/-- The three indices select axis, radius (small or large), and kernel face. -/
abbrev Samples := Bool → Bool → Bool → Scalar

def center (axis large : Bool) : BallPoint :=
  if large then probe true axis (1/2) (by grind) else probe true axis (1/4) (by grind)

def sample (x : Point) : Samples :=
  fun axis large face => response face x (center axis large)

def difference (s : Samples) (axis large : Bool) : Scalar :=
  s axis large true - (s axis large false)⁻¹

def readAxis (s : Samples) (axis : Bool) : Scalar :=
  (8*difference s axis false - difference s axis true) * (9 : Scalar)⁻¹

def decode (s : Samples) : Point := (readAxis s false,readAxis s true)

theorem positive_probe (axis : Bool) (r : Rat) (hr : r*r < 1) :
    probe false axis (-r) (by grind) = probe true axis r hr := by
  apply Subtype.ext
  change axisPoint axis (-(-r)) = axisPoint axis r
  rw [show -(-r) = r by grind]

theorem negative_face (x : Point) (axis : Bool) (r : Rat) (hr : r*r < 1) :
    (response false x (probe true axis r hr))⁻¹ =
      response true x (probe true axis (-r) (by grind)) := by
  have a := cubic_response false axis (-r) (by grind) x
  rw [positive_probe axis r hr] at a
  exact a.trans (cubic_response true axis (-r) (by grind) x).symm

theorem readAxis_sample (x : Point) (axis : Bool) :
    readAxis (sample x) axis = coordinate axis x := by
  refine Eq.trans ?_ (readCoordinate_response true axis x)
  unfold readAxis difference sample center
  simp only [if_true,Bool.false_eq_true,if_false,negative_face]
  rfl

theorem decode_sample (x : Point) : decode (sample x) = x := by
  unfold decode
  rw [readAxis_sample,readAxis_sample]
  rfl

theorem sample_injective {x y : Point} (h : sample x = sample y) : x=y :=
  (decode_sample x).symm.trans ((congrArg decode h).trans (decode_sample y))

def reconstruct (s : Samples) : Samples := sample (decode s)

theorem reconstruct_idempotent (s : Samples) : reconstruct (reconstruct s) = reconstruct s := by
  unfold reconstruct
  rw [decode_sample]

theorem consistent_iff_unique_center (s : Samples) :
    reconstruct s = s ↔ ∃ x, sample x = s ∧ ∀ y, sample y = s → y = x := by
  constructor
  · exact fun h => ⟨decode s,h,fun _ hy => sample_injective (hy.trans h.symm)⟩
  · rintro ⟨x,hx,_⟩
    rw [← hx,reconstruct,decode_sample]

abbrev Signature := {s : Samples // reconstruct s = s}

def encode (x : Point) : Signature := ⟨sample x,by unfold reconstruct; rw [decode_sample]⟩
def point (s : Signature) : Point := decode s.val

theorem point_encode (x : Point) : point (encode x) = x := decode_sample x
theorem encode_point (s : Signature) : encode (point s) = s := Subtype.ext s.property

theorem point_injective {s t : Signature} (h : point s = point t) : s=t :=
  (encode_point s).symm.trans ((congrArg encode h).trans (encode_point t))

theorem recover_response (x : Point) (face : Bool) (z : BallPoint) :
    response face (decode (sample x)) z = response face x z := by rw [decode_sample]

end Concise.NativeDualKernelCoordinates
