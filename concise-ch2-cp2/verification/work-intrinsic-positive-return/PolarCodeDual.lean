import PolarCodePair
import PolarCodeSigns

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

/-- The boost B and compact generator C on homogeneous triples.
    The four equations take only the marked return. In particular both
    signs use the same multiplication, conjugation and two columns. -/
theorem polar_code_dual (r : ReturnsAt K e f o) :
    let p := r.spine
    let A := polar_code_carrier (Links K) e
    let same := polar_code_eq (Q:=Links K) (e:=e)
    let add := polar_code_add p
    let neg := polar_code_neg p
    let mul := polar_code_mul p
    let star := polar_code_star p
    let H := fun x y : A × A => add (mul x.1 (star y.1)) (mul x.2 (star y.2))
    let P := fun x y : A × A × A => add (mul x.1 (star y.1)) (H x.2 y.2)
    let N := fun x y : A × A × A => add (mul x.1 (star y.1)) (neg (H x.2 y.2))
    let B := fun (v : A × A) (x : A × A × A) => (H x.2 v,mul x.1 v.1,mul x.1 v.2)
    let C := fun (v : A × A) (x : A × A × A) => (neg (H x.2 v),mul x.1 v.1,mul x.1 v.2)
    ∀ v x y, same (P (B v x) y) (P x (B v y)) ∧
      same (P (C v x) y) (neg (P x (C v y))) ∧
      same (N (B v x) y) (neg (N x (B v y))) ∧
      same (N (C v x) y) (N x (C v y)) := by
  intro p A same add neg mul star H P N B C v x y
  have R := polar_code_equivalence (Links K) e
  obtain ⟨_,swap,_,_,_,comm,_⟩ := polar_code_laws r
  let U := mul (H x.2 v) (star y.1)
  let V := mul x.1 (star (H y.2 v))
  obtain ⟨l,h⟩ := polar_code_terms r v x.2 y.2 x.1 y.1
  have cu := polar_code_mul_neg r (H x.2 v) (star y.1)
  have cv : same (mul x.1 (star (neg (H y.2 v)))) (neg V) :=
    R.trans (polar_code_prod p (R.refl _) (polar_code_star_neg r _))
      (R.trans (comm x.1 (neg (star (H y.2 v)))) (R.trans (polar_code_mul_neg r _ _)
        (polar_code_opposite p (comm _ _))))
  have flip (a b : A) : same (neg (add a (neg b))) (add b (neg a)) :=
    R.trans (polar_code_neg_add r _ _) (R.trans (polar_code_sum p (R.refl _) (polar_code_neg_neg r _))
      (swap _ _))
  refine ⟨?_,?_,?_,?_⟩
  · exact R.trans (polar_code_sum p (R.refl U) l) (R.trans (swap U V)
      (R.symm (polar_code_sum p (R.refl V) h)))
  · have right := polar_code_opposite p (R.trans (polar_code_sum p cv h) (swap (neg V) U))
    exact R.trans (polar_code_sum p cu l) (R.trans (swap (neg U) V)
      (R.symm (R.trans right (flip U V))))
  · have right := polar_code_opposite p (polar_code_sum p (R.refl V) (polar_code_opposite p h))
    exact R.trans (polar_code_sum p (R.refl U) (polar_code_opposite p l))
      (R.symm (R.trans right (flip V U)))
  exact R.trans (polar_code_sum p cu (polar_code_opposite p l)) (R.trans (swap (neg U) (neg V))
    (R.symm (polar_code_sum p cv (polar_code_opposite p h))))

#print axioms polar_code_dual
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PolarCode
