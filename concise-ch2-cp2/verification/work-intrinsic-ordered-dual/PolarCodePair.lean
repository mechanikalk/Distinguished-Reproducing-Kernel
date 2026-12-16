import PolarCodeChart

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PolarCode
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

variable {A B C D : polar_code_carrier Q e}

theorem polar_code_conj (p : Spine Q e f o) (eq : polar_code_eq A B) :
    polar_code_eq (polar_code_star p A) (polar_code_star p B) := by
  have eqv := polar_code_equivalence Q e
  exact polar_code_gate_respects p (eqv.refl _) eq (eqv.refl _) (eqv.refl _)

theorem polar_code_opposite (p : Spine Q e f o) (eq : polar_code_eq A B) :
    polar_code_eq (polar_code_neg p A) (polar_code_neg p B) := by
  have eqv := polar_code_equivalence Q e
  exact polar_code_gate_respects p (eqv.refl _) (eqv.refl _) eq (eqv.refl _)

theorem polar_code_sum (p : Spine Q e f o) (ac : polar_code_eq A C) (bd : polar_code_eq B D) :
    polar_code_eq (polar_code_add p A B) (polar_code_add p C D) := by
  have eqv := polar_code_equivalence Q e
  exact polar_code_gate_respects p ac (eqv.refl _) (polar_code_opposite p bd) (eqv.refl _)

theorem polar_code_prod (p : Spine Q e f o) (ac : polar_code_eq A C) (bd : polar_code_eq B D) :
    polar_code_eq (polar_code_mul p A B) (polar_code_mul p C D) := by
  have eqv := polar_code_equivalence Q e
  exact polar_code_gate_respects p ac (polar_code_conj p bd) (eqv.refl _) (eqv.refl _)

/-- Both off-diagonal terms in the two forms are computed in
    the recovered incidence arithmetic. -/
theorem polar_code_terms (r : ReturnsAt K e f o) :
    let p := r.spine
    let A := polar_code_carrier (Links K) e
    let add := polar_code_add p
    let mul := polar_code_mul p
    let star := polar_code_star p
    let H := fun x y : A × A => add (mul x.1 (star y.1)) (mul x.2 (star y.2))
    let scale := fun t (v : A × A) => (mul t v.1,mul t v.2)
    ∀ (v x y : A × A) (t s : A),
      polar_code_eq (H (scale t v) y) (mul t (star (H y v))) ∧
      polar_code_eq (H x (scale s v)) (mul (H x v) (star s)) := by
  intro p A add mul star H scale v x y t s
  have R := polar_code_equivalence (Links K) e
  obtain ⟨_,_,_,_,assoc,comm,_,dist,_,sa,sm,ss,_⟩ := polar_code_laws r
  have left (a b : A) :
      polar_code_eq (mul (mul t a) (star b)) (mul t (star (mul b (star a)))) := by
    have rev := R.trans (sm b (star a)) (R.trans
      (polar_code_prod p (R.refl _) (ss a)) (comm (star b) a))
    exact R.trans (assoc t a (star b)) (polar_code_prod p (R.refl t) (R.symm rev))
  have right (a b : A) :
      polar_code_eq (mul b (star (mul s a))) (mul (star s) (mul b (star a))) := by
    exact R.trans (polar_code_prod p (R.refl b) (sm s a))
      (R.trans (R.symm (assoc b (star s) (star a)))
        (R.trans (polar_code_prod p (comm b (star s)) (R.refl _)) (assoc (star s) b (star a))))
  constructor
  · exact R.trans (polar_code_sum p (left v.1 y.1) (left v.2 y.2))
      (R.trans (R.symm (dist t _ _)) (polar_code_prod p (R.refl _) (R.symm (sa _ _))))
  exact R.trans (polar_code_sum p (right v.1 x.1) (right v.2 x.2))
    (R.trans (R.symm (dist (star s) _ _)) (comm (star s) (H x v)))

#print axioms polar_code_conj
#print axioms polar_code_opposite
#print axioms polar_code_sum
#print axioms polar_code_prod
#print axioms polar_code_terms
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PolarCode
