import OrderedPowers

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Ordered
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
open Release RayCycle RowsTurn PolarCode
open NativeIncidencePlane (Power)

local notation "Sc" => polar_code_carrier Q e
local notation "Rc" => polar_code_carrier (Links K) e
local notation "eqc" => polar_code_eq

/-- One and the same scalar change J is skew for both forms.
    The two generators themselves have opposite signs on each form. -/
theorem ordered_skew (r : ReturnsAt K e f o) {a : Rc} (ph : ordered_phase r.spine a)
    (x y : Rc × Rc × Rc) :
    let p := r.spine
    let J := ordered_act p a
    let add := polar_code_add p
    let neg := polar_code_neg p
    let head := fun s t : Rc => polar_code_mul p s (polar_code_star p t)
    let P := fun x y : Rc × Rc × Rc => add (head x.1 y.1) (ordered_h p x.2 y.2)
    let N := fun x y : Rc × Rc × Rc => add (head x.1 y.1) (neg (ordered_h p x.2 y.2))
    eqc (P (J x) y) (neg (P x (J y))) ∧ eqc (N (J x) y) (neg (N x (J y))) := by
  intro p J add neg head P N
  let mul := polar_code_mul p
  let star := polar_code_star p
  have R := polar_code_equivalence (Links K) e
  obtain ⟨_,_,_,_,assoc,comm,_,_,_,_,sm,_⟩ := polar_code_laws r
  have changeSign {l h t : Rc} (left : eqc l (mul a t)) (right : eqc h (mul (star a) t)) :
      eqc l (neg h) := by
    have k := R.trans right (R.trans (polar_code_prod p ph.1 (R.refl t)) (polar_code_mul_neg r a t))
    exact R.trans left (R.symm (R.trans (polar_code_opposite p k) (polar_code_neg_neg r _)))
  have scalar : eqc (head (J x).1 y.1) (neg (head x.1 (J y).1)) :=
    changeSign (assoc a x.1 (star y.1)) (R.trans (polar_code_prod p (R.refl x.1) (sm a y.1))
      (R.trans (R.symm (assoc x.1 (star a) (star y.1)))
        (R.trans (polar_code_prod p (comm x.1 (star a)) (R.refl _)) (assoc (star a) x.1 _))))
  have lin := ordered_h_linear r a x.2 y.2
  have plane := changeSign lin.1 lin.2
  exact ⟨R.trans (polar_code_sum p scalar plane) (R.symm (polar_code_neg_add r _ _)),
    R.trans (polar_code_sum p scalar (polar_code_opposite p plane))
      (R.symm (polar_code_neg_add r _ _))⟩

/-- The shared operator for a completely unconstrained direction map
    passing the two product tests. -/
theorem ordered_J (r : ReturnsAt K e f o) {d : Rc × Rc → Rc × Rc}
    (good : ordered_products r.spine d) :
    let p := r.spine
    let B := ordered_boost p
    let C := ordered_compact p
    let minus := ordered_act p (polar_code_neg p (polar_code_one (Links K) e))
    ∃ a, ordered_phase p a ∧
      let J := ordered_act p a
      (∀ x, ordered_eq3 (J (J x)) (minus x) ∧ ordered_eq3 (J (J (J (J x)))) x) ∧
      (∀ v x, ordered_eq3 (B v (J x)) (J (B v x))) ∧
      (∀ v x, ordered_eq3 (C (d v) x) (J (B v x))) ∧
      ∀ v w u t x, ordered_eq3 (C (d v) (C (d w) (C (d u) (C (d t) x))))
        (B v (B w (B u (B t x)))) := by
  intro p B C minus
  obtain ⟨a,ph,all⟩ := (ordered_products_iff r d).mp good
  refine ⟨a,ph,ordered_fourth r ph,ordered_commute r a,
    fun v x => ordered_rotate r ph.1 (all v) x,?_⟩
  intro v w u t x
  have T := ordered_triple (Links K) e
  have R := polar_code_equivalence (Links K) e
  let m := polar_code_neg p (polar_code_one (Links K) e)
  let z := B u (B t x)
  let y := B v (B w z)
  have h := T.trans (ordered_B_congr p w (good.2 u t x)) (ordered_commute r m w z)
  have k := T.trans (ordered_B_congr p v h) (ordered_commute r m v (B w z))
  have jj := ordered_fourth r ph
  have red := T.trans (jj (ordered_act p a (ordered_act p a y))).1
    (ordered_act_congr p (R.refl m) (jj y).1)
  exact T.trans (good.2 v w _) (T.trans (ordered_act_congr p (R.refl m) k)
    (T.trans (T.symm red) (jj y).2))

#print axioms ordered_skew
#print axioms ordered_J
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Ordered
