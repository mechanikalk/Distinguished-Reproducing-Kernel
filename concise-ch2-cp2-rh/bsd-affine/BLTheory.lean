import BLCompare
import BLMarks

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop}

/-- The same weights recover the index, the original input, the previous
    weights after one pass, and the residual of the total scan. -/
def BLTheory (Q : X → X → Prop) (e o : X) (F : X → X → Prop) : Prop :=
  BOData Q e o (BLWeight Q e o F) ∧
  BLReturn Q e o F (BLWeight Q e o F) ∧
  BOAgree Q e o F (BLWeight Q e o (BLWeight Q e o F)) ∧
  BOAgree Q e o (BODiv Q e o (BLWeight Q e o (BODiv Q e o F))) (BLWeight Q e o F) ∧
  (∀ p k d b u v t, CountPrime Q e o p → rpow_at Q e o p k d → am_mul Q e o p d b →
    BLWeight Q e o F d u → BLWeight Q e o (BODiv Q e o F) b v →
    BLWeight Q e o F b t → IntrinsicSum Q u v t) ∧
  (∀ j G, BORepeat Q e o F j G → BLLayer Q e o F j (BLWeight Q e o G) ∧
    ∀ H, BLLayer Q e o F j H → BOAgree Q e o H (BLWeight Q e o G)) ∧
  ∀ G, BOData Q e o G → BLReturn Q e o F G →
    BOAgree Q e o G (BLWeight Q e o F) ∧ BLReturn Q e o G F ∧
    (∀ n u v, rc_count Q e o n → BOScan Q e o (BLAt Q e o F G n) o n u →
      BOTotal Q e o (BLIndex Q) n v → SameRow Q u v) ∧
    (∀ n u v z, rc_count Q e o n → ¬ SameRow Q n o → BOTotal Q e o F n u →
      BOScan Q e o (BLRest Q e o F G n) o n v → BOTotal Q e o (BLIndex Q) n z →
      IntrinsicSum Q u v z) ∧
    (G e e → (BOThin Q e o F ↔ BLClose Q e o G))

theorem bl_theory (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (unit : F e e) : BLTheory Q e o F :=
  ⟨bl_data w data,bl_reproduce w data unit,bl_twice w data unit,bl_shift w data unit,
    fun _ _ _ _ _ _ _ => bl_power w data unit,
    fun _ _ path => ⟨bl_layer w data unit path,fun _ => bl_forced w data unit path⟩,
    fun _ coeff ret => ⟨bl_unique w data unit coeff ret,bl_flip w data coeff ret,
      fun _ _ _ => bl_total w data coeff ret,
      fun _ _ _ _ => bl_drop w data unit coeff ret,fun norm => bl_close w data coeff norm ret⟩⟩

def BLCurve (Q : X → X → Prop) (e o A B h : X) : Prop :=
  (∀ p N d v, CountPrime Q e o p → ¬ CountDvd Q e o p h → BUCount Q e o A B p N →
    am_mul Q e o p p d → BLWeight Q e o (BUCoeff Q e o A B h) d v → am_mul Q e o p N v) ∧
  (∀ j F, BORepeat Q e o (BUCoeff Q e o A B h) j F →
    (∀ H, BVList Q e o A B j H → BLMarks Q e o A B H F) ∧
    (BUIndependent Q e o A B j → ∃ C H, BVPick Q e o A B j C H ∧ BLMarks Q e o A B H F)) ∧
  (∀ j, rc_count Q e o j → BLCompare Q e o A B h j) ∧
  (BUClaim Q e o A B h ↔ BLQuestion Q e o A B h)

theorem bl_curve (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) : BLCurve Q e o A B h := by
  have data := (bu_reading w hA hB mask).1
  have ret := bl_reproduce w data (bu_start am_refl am_refl)
  exact ⟨fun _ _ _ _ => bl_grid_square w hA hB mask (bl_data w data) ret,
    fun _ _ path => ⟨fun _ => bl_marks w hA hB mask nh path,
      bl_independent w hA hB mask nh path⟩,
    fun _ => bl_compare w hA hB mask nh,bl_question w hA hB mask nh⟩

#print axioms BLTheory
#print axioms bl_theory
#print axioms BLCurve
#print axioms bl_curve
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
