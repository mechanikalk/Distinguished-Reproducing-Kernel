import OrderedCongr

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

theorem ordered_h_linear (r : ReturnsAt K e f o) (a : Rc) (x y : Rc × Rc) :
    let p := r.spine
    eqc (ordered_h p (ordered_scale p a x) y) (polar_code_mul p a (ordered_h p x y)) ∧
    eqc (ordered_h p x (ordered_scale p a y))
      (polar_code_mul p (polar_code_star p a) (ordered_h p x y)) := by
  intro p
  have R := polar_code_equivalence (Links K) e
  obtain ⟨_,_,_,_,assoc,comm,_,dist,_⟩ := polar_code_laws r
  exact ⟨R.trans (polar_code_sum p (assoc a x.1 _) (assoc a x.2 _)) (R.symm (dist _ _ _)),
    R.trans (polar_code_terms r y x x a a).2 (comm _ _)⟩

theorem ordered_commute (r : ReturnsAt K e f o) (a : Rc) (v : Rc × Rc) (x : Rc × Rc × Rc) :
    let p := r.spine
    ordered_eq3 (ordered_boost p v (ordered_act p a x))
      (ordered_act p a (ordered_boost p v x)) := by
  intro p
  obtain ⟨_,_,_,_,assoc,_⟩ := polar_code_laws r
  exact ⟨(ordered_h_linear r a x.2 v).1,assoc a x.1 v.1,assoc a x.1 v.2⟩

theorem ordered_rotate (r : ReturnsAt K e f o) {a : Rc}
    (sk : eqc (polar_code_star r.spine a) (polar_code_neg r.spine a))
    {u v : Rc × Rc} (uv : ordered_eq2 u (ordered_scale r.spine a v)) (x : Rc × Rc × Rc) :
    let p := r.spine
    ordered_eq3 (ordered_compact p u x) (ordered_act p a (ordered_boost p v x)) := by
  intro p
  have R := polar_code_equivalence (Links K) e
  have T := ordered_triple (Links K) e
  obtain ⟨_,_,_,_,assoc,comm,_⟩ := polar_code_laws r
  have flip (b : Rc) := R.trans (R.symm (assoc x.1 a b))
    (R.trans (polar_code_prod p (comm x.1 a) (R.refl b)) (assoc a x.1 b))
  have h := R.trans (ordered_h_linear r a x.2 v).2
    (R.trans (polar_code_prod p sk (R.refl _)) (polar_code_mul_neg r a _))
  exact T.trans (ordered_C_congr p uv (T.refl x))
    ⟨R.trans (polar_code_opposite p h) (polar_code_neg_neg r _),flip v.1,flip v.2⟩

#print axioms ordered_h_linear
#print axioms ordered_commute
#print axioms ordered_rotate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Ordered
