import NativePairedActionsSelection

/-! The supported report includes action laws, the return from either reading, and the calibration boundary. Each conditional retains its own hypotheses. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed Direction
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l m : X}

open Generation Continuity AreaLaw OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open OrbitPlane.Polar.Reproduction.Paired

structure PairedActionsReport (Q : X → X → Prop) (e f i : X) : Prop where
  prior : TableResponseReport Q e f i
  recovery : ∀ K o, Rebuilds K e f o ↔ Datum K e f o
  dual : ∀ K o, Rebuilds K e f o ↔ ∃ L, Polar.Closure K L e f o ∧
    ∀ B, Polar.Closure K B e f o → Agree B L
  frame : ∀ K o, MotionData K e f o → Paired.Frame K e f o
  select : ∀ K o, Rebuilds K e f o ↔ MotionData K e f o ∧ AtUnit K e f o
  operations : ∀ K o, Paired.Frame K e f o → Operations K e f o
  anisotropy : ∀ K o, Paired.Frame K e f o → ∀ x, Test K e o x x o ↔ x=o
  inverse : ∀ K o, Paired.Frame K e f o → ∀ a, Active (KernelEdges K) e a →
    ∃ b, Active (KernelEdges K) e b ∧ Reciprocal K e o a b ∧ Reciprocal K e o b a ∧
      (∀ c, Reciprocal K e o a c ∨ Reciprocal K e o c a → c=b) ∧
      (∀ x y, Move K e o a x y ↔ Move K e o b y x)
  measure : ∀ K o, Input K e f o → ∀ x y,
    ∃ q t, Ratios K e f o x y q t ∧ ShiftBy (KernelEdges K) e f o t q e ∧
      ∀ a b, Ratios K e f o x y a b → a=q ∧ b=t
  survival : ∀ K o, Input K e f o → (Persists K o ↔ Rebuilds (Reread K) e f o)
  synchronized : ∀ K o, MotionData K e f o → ∀ A, Projected K e f o A →
    let J := Reconstitute A
    Rebuilds J e f o ∧ Projected J e f o A ∧ Calculates K e f o A ∧
    (∀ M N, Action K o M N ↔ Action J o M N) ∧
    (∀ x y q t, Flow.Rebuild A x y q t ↔ Ratios K e f o x y q t) ∧
    (Agree K J ↔ Rebuilds K e f o)
  partialInput : ∀ K o, Input K e f o → Occupied K e o → ∀ A, Projected K e f o A →
    let J := Reconstitute A
    Calculates K e f o A ∧ Rebuilds J e f o ∧ Projected J e f o A ∧
    (∀ x y z, K x y z → J x y z) ∧
    ∀ L g j k, Rebuilds L g j k → Projected L g j k A → e=g ∧ o=k ∧ Agree J L
  limit : ∀ K o, Datum K e f o →
    let J := Projective.form (KernelEdges K) e true
    MotionData J e f o ∧ ¬ AtUnit J e f o ∧
    ∀ A, Projected J e f o A → Calculates J e f o A ∧
      Agree K (Reconstitute A) ∧ ¬ Agree J (Reconstitute A)
  recover : Sweep Q e → ∀ K o, Origin Q o → Agree K (Dual Q e true) → Rebuilds K e f o

theorem pairedActions_report (h : Three Q e f i) : PairedActionsReport Q e f i := by
  have r := tableResponse_report h
  refine ⟨r,fun _ _ => rebuilds_iff,fun _ _ => Paired.bootstrap,fun _ _ => motion_frame,
    fun _ _ => Paired.unit_iff,fun _ _ => Paired.Frame.operations,fun _ _ => Paired.Frame.anisotropy,
    ?_,fun _ _ d => d.sound.measurements,fun _ _ => Input.survive,
    fun _ _ m _ => motion_arithmetic m,
    fun _ _ d v _ w => ⟨d.calculates v w,d.feedback v w⟩,
    fun _ _ => first_unit,fun s K o ho k => rebuilds_iff.mpr
      (pencil_data_iff.mp (free_iff.mp (r.recover s K o ho k)))⟩
  intro K o d a ha
  obtain ⟨_,n,l,v,u,t,_⟩ := d.reciprocal ha
  exact ⟨_,n,l,v,u,t⟩

#print axioms PairedActionsReport
#print axioms pairedActions_report
end Concise.NativeIncidenceDiagram.LocalBook.Profile
