import PolarCodeRead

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

/-- Fix only the spatial velocity block. The adjoint tests at the
    base force the entire unknown block, even for an arbitrary function
    L. At nonzero velocity the alternatives are mutually exclusive. -/
theorem polar_code_forced (r : ReturnsAt K e f o) :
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
    let Z := polar_code_zero p
    let E := polar_code_one (Links K) e
    let base := (E,Z,Z)
    let lift := fun w : A × A => (Z,w)
    let off := fun (v : A × A) (L : A × A → A) (x : A × A × A) =>
      (L x.2,mul x.1 v.1,mul x.1 v.2)
    ∀ v L,
      let B := fun w => H w v
      let C := fun w => neg (H w v)
      let D := off v L
      (((∀ w, same (P (D (lift w)) base) (P (lift w) (D base))) ∨
        (∀ w, same (N (D (lift w)) base) (neg (N (lift w) (D base))))) →
        ∀ w, same (L w) (B w)) ∧
      (((∀ w, same (P (D (lift w)) base) (neg (P (lift w) (D base)))) ∨
        (∀ w, same (N (D (lift w)) base) (N (lift w) (D base)))) →
        ∀ w, same (L w) (C w)) ∧
      (same (B v) (C v) → same v.1 Z ∧ same v.2 Z) := by
  intro p A same add neg mul star H P N Z E base lift off v L B C D
  have R := polar_code_equivalence (Links K) e
  refine ⟨?_,?_,?_⟩
  · intro sign w
    obtain ⟨a,b,c,d⟩ := polar_code_read r v L w
    rcases sign with pos|neg'
    · exact R.trans (R.symm a) (R.trans (pos w) c)
    exact R.trans (R.symm b) (R.trans (neg' w)
      (R.trans (polar_code_opposite p d) (polar_code_neg_neg r _)))
  · intro sign w
    obtain ⟨a,b,c,d⟩ := polar_code_read r v L w
    rcases sign with pos|neg'
    · exact R.trans (R.symm a) (R.trans (pos w) (polar_code_opposite p c))
    exact R.trans (R.symm b) (R.trans (neg' w) d)
  intro both
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,aniso,_⟩ := polar_code_laws r
  obtain ⟨w,hw,hn⟩ := both
  have zero := p.double_zero ⟨o,p.origin,(polar_code_neg_read p hw).mp hn⟩
  obtain rfl := p.pin zero
  exact aniso v.1 v.2 ⟨_,hw,polar_code_zero_read p⟩

#print axioms polar_code_forced
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PolarCode
