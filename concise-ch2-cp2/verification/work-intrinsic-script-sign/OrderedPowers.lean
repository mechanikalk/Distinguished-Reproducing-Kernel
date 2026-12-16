import OrderedProducts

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

theorem ordered_act_one (r : ReturnsAt K e f o) (x : Rc × Rc × Rc) :
    ordered_eq3 (ordered_act r.spine (polar_code_one (Links K) e) x) x := by
  have R := polar_code_equivalence (Links K) e
  have h := ordered_one r (R.refl (polar_code_one (Links K) e))
  exact ⟨(h (x.1,x.1)).1,h x.2⟩

theorem ordered_fourth (r : ReturnsAt K e f o) {a : Rc}
    (ph : ordered_phase r.spine a) (x : Rc × Rc × Rc) :
    let p := r.spine
    let J := ordered_act p a
    ordered_eq3 (J (J x)) (ordered_act p (polar_code_neg p (polar_code_one (Links K) e)) x) ∧
    ordered_eq3 (J (J (J (J x)))) x := by
  intro p J
  let E := polar_code_one (Links K) e
  let m := polar_code_neg p E
  have T := ordered_triple (Links K) e
  have R := polar_code_equivalence (Links K) e
  obtain ⟨_,_,_,_,_,comm,mul1,_⟩ := polar_code_laws r
  have mm : eqc (polar_code_mul p m m) E :=
    R.trans (polar_code_mul_neg r E m)
      (R.trans (polar_code_opposite p (R.trans (comm E m) (mul1 m))) (polar_code_neg_neg r E))
  have two (v : Rc × Rc × Rc) := T.trans (ordered_twice r a a v)
    (ordered_act_congr p ph.2 (T.refl v))
  exact ⟨two x,T.trans (two (J (J x))) (T.trans (ordered_act_congr p (R.refl m) (two x))
    (T.trans (ordered_twice r m m x) (T.trans (ordered_act_congr p mm (T.refl x))
      (ordered_act_one r x))))⟩

/-- The same factor passes through an arbitrary finite ordered word
    of boosts. The list is preserved without any permutation. -/
theorem ordered_all_words (r : ReturnsAt K e f o) {a : Rc} (ph : ordered_phase r.spine a)
    {d : Rc × Rc → Rc × Rc} (scale : ∀ v, ordered_eq2 (d v) (ordered_scale r.spine a v))
    (vs : List (Rc × Rc)) (x : Rc × Rc × Rc) :
    let p := r.spine
    let E := polar_code_one (Links K) e
    let B := ordered_boost p
    let C := fun v => ordered_compact p (d v)
    let factor := fun (_ : Rc × Rc) => polar_code_mul p a
    ordered_eq3 (vs.foldr C x) (ordered_act p (vs.foldr factor E) (vs.foldr B x)) := by
  intro p E B C factor
  have R := polar_code_equivalence (Links K) e
  have T := ordered_triple (Links K) e
  induction vs with
  | nil => exact T.symm (ordered_act_one r x)
  | cons v vs ih =>
    let b := vs.foldr factor E
    let y := vs.foldr B x
    have inner := T.trans (ordered_B_congr p v ih) (ordered_commute r b v y)
    exact T.trans (ordered_rotate r ph.1 (scale v) (vs.foldr C x))
      (T.trans (ordered_act_congr p (R.refl a) inner) (ordered_twice r a b (B v y)))

#print axioms ordered_act_one
#print axioms ordered_fourth
#print axioms ordered_all_words
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Ordered
