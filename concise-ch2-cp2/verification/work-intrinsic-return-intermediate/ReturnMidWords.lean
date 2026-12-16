import ReturnMidReflection


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}

local notation "Rc" => polar_code_carrier (Links K) e
local notation "eqc" => polar_code_eq
local notation "Vec" => (Rc × Rc)
local notation "Vec3" => (Rc × Rc × Rc)
local notation "Zc" => polar_code_zero
local notation "Ec" => polar_code_one (Links K) e
local notation "ng" => polar_code_neg

/-- The same reflection can be placed at either end of the mixed
    word. This identity holds for arbitrary directions. -/
theorem mi_words (r : ReturnsAt K e f o) (u v : Vec) (x : Vec3) :
    let p := r.spine
    let B := ordered_boost p v
    let C := ordered_compact p
    let J := mi_reflect p
    let T := fun y => C u (B y)
    let A := fun y => C u (C v y)
    let S := fun y => B (B y)
    ordered_eq3 (A x) (J (T x)) ∧ ordered_eq3 (T (J x)) (A x) ∧
      ordered_eq3 (S (J x)) (J (S x)) := by
  intro p B C J T A S
  have R := polar_code_equivalence (Links K) e
  have P := ordered_pair (Links K) e
  have h := (mi_generators r v x).1
  have flip (w : Vec) :
      ordered_eq2 (ordered_scale p (C v x).1 w) (J (Zc p,ordered_scale p (B x).1 w)).2 :=
    ⟨polar_code_mul_neg r _ _,polar_code_mul_neg r _ _⟩
  exact ⟨⟨R.refl _,flip u⟩,ordered_C_congr p (P.refl u) h,
    (ordered_triple _ _).trans (ordered_B_congr p v h) ⟨R.refl _,flip v⟩⟩

/-- Replacing the mixed product by the compact product preserves
    the square. -/
theorem mi_word_square (r : ReturnsAt K e f o) (u v : Vec) (x : Vec3) :
    let p := r.spine
    let B := ordered_boost p v
    let C := ordered_compact p
    let T := fun y => C u (B y)
    let A := fun y => C u (C v y)
    ordered_eq3 (A (A x)) (T (T x)) := by
  intro p B C T A
  have E := ordered_triple (Links K) e
  have w := mi_words r u v
  have j : ordered_eq3 (mi_reflect p (A x)) (T x) :=
    E.trans (mi_reflect_congr p (w x).1) (mi_involution r _)
  exact E.trans (E.symm (w (A x)).2.1)
    (ordered_C_congr p ((ordered_pair _ _).refl _) (ordered_B_congr p v j))

#print axioms mi_words
#print axioms mi_word_square
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
