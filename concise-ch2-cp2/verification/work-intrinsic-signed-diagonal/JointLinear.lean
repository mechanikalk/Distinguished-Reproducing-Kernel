import JointRelation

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
variable {e f o : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn PolarCode Ordered Positive ScriptSign
open NativeIncidencePlane (Power)

local notation "Sc" => polar_code_carrier Q e
local notation "Rc" => polar_code_carrier (Links K) e
local notation "eqc" => polar_code_eq

local notation "V" => (Rc × Rc)
local notation "W" => (Rc × Rc × Rc)
local notation "Z" => polar_code_zero
local notation "E" => polar_code_one (Links K) e
local notation "mul" => polar_code_mul
local notation "add" => polar_code_add
local notation "neg" => polar_code_neg
local notation "star" => polar_code_star

variable {c : Bool}

/-- Addition on triples uses the incidence sum in each coordinate. -/
def joint_sum (p : Spine Q e f o) (x y : Sc × Sc × Sc) :=
  (add p x.1 y.1,add p x.2.1 y.2.1,add p x.2.2 y.2.2)

theorem joint_distribute (r : ReturnsAt K e f o) (a b d : Rc) :
    let p := r.spine
    eqc (mul p (add p a b) d) (add p (mul p a d) (mul p b d)) := by
  intro p
  have R := polar_code_equivalence (Links K) e
  obtain ⟨_,_,_,_,_,comm,_,dist,_⟩ := polar_code_laws r
  exact R.trans (comm _ d) (R.trans (dist d a b) (polar_code_sum p (comm d a) (comm d b)))

theorem joint_h_add (r : ReturnsAt K e f o) (x y : W) (v : V) :
    let p := r.spine
    eqc (ordered_h p (joint_sum p x y).2 v) (add p (ordered_h p x.2 v) (ordered_h p y.2 v)) := by
  intro p
  have R := polar_code_equivalence (Links K) e
  obtain ⟨assoc,swap,_⟩ := polar_code_laws r
  have shuffle (a b c d : Rc) :
      eqc (add p (add p a b) (add p c d)) (add p (add p a c) (add p b d)) := by
    have inside := R.trans (R.symm (assoc b c d)) (R.trans
      (polar_code_sum p (swap b c) (R.refl d)) (assoc c b d))
    exact R.trans (assoc _ _ _) (R.trans (polar_code_sum p (R.refl a) inside) (R.symm (assoc a c _)))
  exact R.trans (polar_code_sum p
    (joint_distribute r x.2.1 y.2.1 (star p v.1))
    (joint_distribute r x.2.2 y.2.2 (star p v.2))) (shuffle _ _ _ _)

theorem joint_generator_linear (r : ReturnsAt K e f o) (c : Bool) (v : V) (x y : W) (a : Rc) :
    let p := r.spine
    let G := joint_generator p c v
    ordered_eq3 (G (joint_sum p x y)) (joint_sum p (G x) (G y)) ∧
      ordered_eq3 (G (ordered_act p a x)) (ordered_act p a (G x)) := by
  intro p G
  have R := polar_code_equivalence (Links K) e
  have l := joint_h_add r x y v
  have d := joint_distribute r x.1 y.1 v.1
  have f := joint_distribute r x.1 y.1 v.2
  have act := ordered_commute r a v x
  cases c
  · exact ⟨⟨l,d,f⟩,act⟩
  obtain ⟨_,_,_,_,_,comm,_⟩ := polar_code_laws r
  let h := ordered_h p x.2 v
  have k := R.trans (comm a (neg p h))
    (R.trans (polar_code_mul_neg r h a) (polar_code_opposite p (comm h a)))
  exact ⟨⟨R.trans (polar_code_opposite p l) (polar_code_neg_add r _ _),d,f⟩,
    R.trans (polar_code_opposite p act.1) (R.symm k),act.2⟩

/-- A total tested relation respects all scalar-code representatives,
    is single valued on labels and preserves addition and scalar products. -/
theorem joint_linear (r : ReturnsAt K e f o) {D : W → W → Prop}
    (total : ∀ x, ∃ y, D x y) (test : joint_tests r.spine c D) :
    let p := r.spine
    (∀ x a y b, D x a → D y b → ordered_eq3 x y → ordered_eq3 a b) ∧
    (∀ x a y b u, D x a → D y b → D (joint_sum p x y) u → ordered_eq3 u (joint_sum p a b)) ∧
    ∀ t x a b, D x a → D (ordered_act p t x) b → ordered_eq3 b (ordered_act p t a) := by
  intro p
  have T := ordered_triple (Links K) e
  have P := ordered_pair (Links K) e
  have R := polar_code_equivalence (Links K) e
  obtain ⟨v,identify,_⟩ := (joint_classify r c D total).mp test
  have force := (identify v).mpr (P.refl v)
  refine ⟨?_,?_,?_⟩
  · intro x a y b xa yb same
    refine T.trans (force x a xa) (T.trans ?_ (T.symm (force y b yb)))
    cases c
    · exact ordered_B_congr p v same
    · exact ordered_C_congr p (P.refl v) same
  · intro x a y b u xa yb step
    have l := T.symm (force x a xa)
    have k := T.symm (force y b yb)
    exact T.trans (force _ _ step) (T.trans (joint_generator_linear r c v x y E).1
      ⟨polar_code_sum p l.1 k.1,polar_code_sum p l.2.1 k.2.1,polar_code_sum p l.2.2 k.2.2⟩)
  intro t x a b xa step
  exact T.trans (force _ _ step) (T.trans (joint_generator_linear r c v x x t).2
    (ordered_act_congr p (R.refl t) (T.symm (force _ _ xa))))

#print axioms joint_sum
#print axioms joint_distribute
#print axioms joint_h_add
#print axioms joint_generator_linear
#print axioms joint_linear
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
