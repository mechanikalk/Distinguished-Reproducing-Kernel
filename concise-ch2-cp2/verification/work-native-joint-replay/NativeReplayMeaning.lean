import NativeReplayQueries
import NativeReplaySecants
import NativeReplaySteps

/-! All implications are interpreted for arbitrary relations and marks.
Some addresses refer to comparison objects in the proof. Neither
observation criterion needs these objects as inputs. -/
set_option genInjectivity false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
namespace Concise.NativeIncidenceDiagram.Journal
open NativeClosureProof
open NativeIncidencePlane (Origin Radial Plus Times Conjugate Numeral Inverse Pairing)
open NativeRelationSelection (orthogonal)
open NativeCauchyScalars (imag)
open NativeIncidenceClaims (fullBits)
variable {X : Type}

def meaning (Q : X → X → Prop) (e f i : X) : Interpretation
  | 0 => ¬ Box Q
  | 1 => LeanPencils Q e f
  | 2 => LeanDrawings Q e f i
  | 3 => RapidTests Q e f i
  | 4 => MeetsEdges Q e f i
  | 5 => Separates Q e f i
  | 6 => Finishes Q e f i
  | 7 => Coherent Q e f i
  | 8 => ∀ n x, Numeral Q e f (n+1) x → ¬ Origin Q x
  | 9 => FiniteDrawings Q e f i
  | 10 => HasPartialAxis Q e f i
  | 11 => DenseAxis Q e f i
  | 12 => DrawingLimits Q e f i
  | 13 => ∃ s, AxisData Q e f s ∧ s imag=i
  | 14 => MarkedChart Q e f i
  | 15 => Pencils Q e f
  | 16 => GeometricDrawings Q e f i
  | 17 => Calibrates Q e f i
  | 18 => Frame Q e f
  | 19 => Nonempty (Relabel (@orthogonal 2) Q)
  | 20 => ∀ b, Report Q b ↔ b=fullBits
  | 21 => PointLaws Q e f
  | 22 => ArithmeticLaws Q e f
  | 23 => MetricLaws Q e f
  | 24 => ∃ a b, a≠b ∧ ∀ c, Calibrates Q e f c ↔ c=a ∨ c=b
  | 25 => Foundations Q e f
  | 26 => ∀ x, Radial Q e x → (¬ Origin Q x ↔ ∃ y, Inverse Q e f x y ∧ Times Q e f x y e ∧ Times Q e f y x e ∧ ∀ z, Inverse Q e f x z → z=y)
  | 27 => ∀ x z, Pairing Q e f x x z → (Origin Q z ↔ Origin Q x)
  | 28 => ∀ sign x y q t, Metric Q e f sign x y q t → Conjugate Q e f q q ∧ Conjugate Q e f t t ∧ Plus Q e f q t e
  | 29 => ∀ m, Relabel (@orthogonal m) Q → m=2
  | 30 => ∃ k j, FromChords k j ∧ Incidence k=Q
  | 31 => IntegerSteps Q e f
  | 32 => CodeAgreement Q e f
  | 33 => PointTests Q e f i
  | 34 => ∀ sign k, SecantReadout Q e f sign k ↔ ∀ x y, SignedVolume Q e f sign x y (k x y)
  | _ => False

theorem outside (Q : X → X → Prop) (e f i : X) (n : Nat) (h : meaning Q e f i n) :
    n<35 := by
  unfold meaning at h
  split at h <;> first | contradiction | decide

#print axioms meaning
end Concise.NativeIncidenceDiagram.Journal
