import PolarCodeDual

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

/-- The two homogeneous pairings against the base determine the
    missing scalar block of a generator from a single family of tests. -/
theorem polar_code_read (r : ReturnsAt K e f o) :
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
    ∀ v L w, same (P (off v L (lift w)) base) (L w) ∧
      same (N (off v L (lift w)) base) (L w) ∧
      same (P (lift w) (off v L base)) (H w v) ∧
      same (N (lift w) (off v L base)) (neg (H w v)) := by
  intro p A same add neg mul star H P N Z E base lift off v L w
  have R := polar_code_equivalence (Links K) e
  obtain ⟨_,swap,addZ,_,_,comm,mulE,_⟩ := polar_code_laws r
  have z := polar_code_zero_read p
  have u := polar_code_one_read (Links K) e
  have zstar := (polar_code_star_read p z).mpr (adjoint_zero p)
  have ustar := (polar_code_star_read p u).mpr (adjoint_unit p)
  have mZ (a : A) : same (mul a (star Z)) Z := by
    obtain ⟨_,ra,ax,_⟩ := a.property
    exact ⟨_,(polar_code_mul_read p ax zstar).mpr (p.times_zero_right ra),z⟩
  have Zm (a : A) : same (mul Z a) Z := by
    obtain ⟨_,ra,ax,_⟩ := a.property
    exact ⟨_,(polar_code_mul_read p z ax).mpr (p.times_zero_left ra),z⟩
  have nz : same (neg Z) Z := ⟨_,(polar_code_neg_read p z).mpr
    ((Seed.moves p.incidence p.moves).plus_zero (zero_axis p.origin) p.origin),z⟩
  have le : same (mul (L w) (star E)) (L w) :=
    R.trans (polar_code_prod p (R.refl _) ⟨_,ustar,u⟩) (mulE _)
  have lh : same (H (off v L (lift w)).2 base.2) Z :=
    R.trans (polar_code_sum p (mZ _) (mZ _)) (addZ Z)
  have unit (a : A) : same (mul E a) a := R.trans (comm E a) (mulE a)
  have rh : same (H w (off v L base).2) (H w v) :=
    polar_code_sum p (polar_code_prod p (R.refl _) (polar_code_conj p (unit _)))
      (polar_code_prod p (R.refl _) (polar_code_conj p (unit _)))
  have left (a : A) : same (add Z a) a := R.trans (swap Z a) (addZ a)
  exact ⟨R.trans (polar_code_sum p le lh) (addZ _),
    R.trans (polar_code_sum p le (R.trans (polar_code_opposite p lh) nz)) (addZ _),
    R.trans (polar_code_sum p (Zm _) rh) (left _),
    R.trans (polar_code_sum p (Zm _) (polar_code_opposite p rh)) (left _)⟩

#print axioms polar_code_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PolarCode
