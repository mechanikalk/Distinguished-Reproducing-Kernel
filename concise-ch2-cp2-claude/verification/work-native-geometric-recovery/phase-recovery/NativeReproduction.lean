import NativeIntrinsicArithmetic
import NativeAxisMeasurement

/-! Re-evaluate the whole joint relation and its input domain using the
recovered operator arithmetic. Any admitted direction reads out the same
coefficient. The comparisons below are on the completed native carrier. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 2400000
namespace Concise.NativeReproduction
open NativeCompletedScalarAlgebra
open NativeCompletedPointGeometry (Point pairing pointNorm)
open NativeIntrinsicOperators (Op Raw Tests coefficient op tests_iff coefficient_eq coefficient_op)
open NativeCompletedCompanionScalars (scalarAction)
open NativeJointSigned (Input Family Specified direction direction_unit seed NState NOutput)
open NativeCompletedDatumBridge (scalarOps)
open NativeJointTypedMeaning (ScalarOps)
open NativeJointGenericSentence (Generated Admitted Relation)
open NativeGeometricFixedPoint (Arithmetic arithmetic Fits fits_unique)
open NativeAxisConstruction (read mark read_add read_neg read_mul read_conj read_inv read_mark
  read_zero read_unit)
variable {I : Type} {f : Family I}

/-- Only the event equation is required. There is no nonzero-output clause. -/
def Events (f : Family I) : Prop :=
  ∀ face (s : Input face I), Relation scalarOps face s.val (f.1 face,f.2 face s)

theorem events_iff (f : Family I) : Events f ↔ Specified I f := by
  refine ⟨fun h face => ⟨?_,h face⟩,fun h face => (h face).2⟩
  have he : f.1 face=NativeJointSigned.canonical face :=
    (NativeJointSigned.exact_return (h face (seed face I))).1
  rw [he]
  exact NativeJointSigned.kernel_nonzero face

def readAt (f : Family I) (u : Point) (F : Op I f.1) : Scalar :=
  NativeCompletedQuadrance.readOverlap f.1 (F.val u) u

theorem readAt_eq (hf : Specified I f) (u : Point) (hu : pointNorm u=1) (F : Op I f.1) :
    readAt f u F=coefficient hf F := by
  rw [readAt,NativeCompletedQuadrance.readOverlap_eq f hf,coefficient_eq hf F]
  simp only [scalarAction,pairing,pointNorm] at hu ⊢
  grind only

def fromOperators (hf : Specified I f) (A : Raw I f.1) (u : Point) : ScalarOps Scalar :=
  ⟨readAt f u A.base, readAt f u A.unit,
    fun x => readAt f u (A.minus (op hf x)),
    fun x y => readAt f u (A.plus (op hf x) (op hf y)),
    fun x y => readAt f u (A.times (op hf x) (op hf y)),
    fun x => readAt f u (A.reciprocal (op hf x)),
    fun x => readAt f u (A.mirror (op hf x))⟩

def fromAxis (A : Arithmetic) : ScalarOps Scalar :=
  ⟨read A.base,read A.one,fun x => read (A.minus (mark x)),
    fun x y => read (A.plus (mark x) (mark y)),
    fun x y => read (A.times (mark x) (mark y)),
    fun x => read (A.reciprocal (mark x)),fun x => read (A.mirror (mark x))⟩

theorem operator_roundtrip (hf : Specified I f) (A : Raw I f.1) (hA : Tests A)
    (u : Point) (hu : pointNorm u=1) : fromOperators hf A u=scalarOps := by
  rw [(tests_iff hf _).mp hA]
  simp only [fromOperators,NativeIntrinsicOperators.recovered,readAt_eq hf u hu,coefficient_op]
  rfl

theorem axis_roundtrip (hf : Specified I f) (A : Arithmetic) (hA : Fits I f.1 A) :
    fromAxis A=scalarOps := by
  rw [NativeJointSigned.specified_eq_selected _ hf] at hA
  rw [fits_unique _ hA]
  simp only [fromAxis,arithmetic,read_add,read_neg,read_mul,read_conj,read_inv,
    read_zero,read_unit,read_mark]
  rfl

theorem agreement (hf : Specified I f) (A : Raw I f.1) (hA : Tests A)
    (B : Arithmetic) (hB : Fits I f.1 B) {sign : Bool} (s : Input sign I) :
    fromOperators hf A (direction s)=fromAxis B :=
  (operator_roundtrip hf A hA _ (direction_unit s)).trans (axis_roundtrip hf B hB).symm

/-- Both directions include arbitrary candidate states and outputs, and
all finite row presentations of every section. -/
def Replays (ops : ScalarOps Scalar) : Prop :=
  ∀ (J : Type) (sign : Bool) (s : NState J),
    (Generated ops sign s ↔ Generated scalarOps sign s) ∧
    (Admitted ops sign s ↔ Admitted scalarOps sign s) ∧
    ∀ y : NOutput J, Relation ops sign s y ↔ Relation scalarOps sign s y

theorem replay (hf : Specified I f) (A : Raw I f.1) (hA : Tests A)
    {sign : Bool} (s : Input sign I) : Replays (fromOperators hf A (direction s)) := by
  rw [operator_roundtrip hf A hA _ (direction_unit s)]
  exact fun _ _ _ => ⟨Iff.rfl,Iff.rfl,fun _ => Iff.rfl⟩

theorem formula_roundtrip (hf : Specified I f) (A : Raw I f.1) (hA : Tests A)
    {sign : Bool} (s : Input sign I) (J : Type)
    (p : NativeJointElaboration.TypedFormula []) :
    NativeJointTypedMeaning.evalFormula (Index := J) (fromOperators hf A (direction s)) p .nil ↔
    NativeJointTypedMeaning.evalFormula (Index := J) scalarOps p .nil := by
  rw [operator_roundtrip hf A hA _ (direction_unit s)]

end Concise.NativeReproduction
