import PolarCodeCut

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PolarCode
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw Rows
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

variable {A B C T U V : polar_code_carrier Q e}

/-- All five operations are composites of a single geometric intercept. -/
def polar_code_star (p : Spine Q e f o) (A : polar_code_carrier Q e) : polar_code_carrier Q e :=
  polar_code_gate p (polar_code_one Q e) A (polar_code_zero p) (polar_code_one Q e)

def polar_code_neg (p : Spine Q e f o) (A : polar_code_carrier Q e) : polar_code_carrier Q e :=
  polar_code_gate p (polar_code_zero p) (polar_code_one Q e) A (polar_code_one Q e)

def polar_code_add (p : Spine Q e f o) (A B : polar_code_carrier Q e) : polar_code_carrier Q e :=
  polar_code_gate p A (polar_code_one Q e) (polar_code_neg p B) (polar_code_one Q e)

def polar_code_mul (p : Spine Q e f o) (A B : polar_code_carrier Q e) : polar_code_carrier Q e :=
  polar_code_gate p A (polar_code_star p B) (polar_code_zero p) (polar_code_one Q e)

def polar_code_inv (p : Spine Q e f o) (A : polar_code_carrier Q e) : polar_code_carrier Q e :=
  polar_code_gate p (polar_code_one Q e) (polar_code_one Q e) (polar_code_zero p) (polar_code_star p A)

theorem polar_code_star_read (p : Spine Q e f o) (ax : A.val x) :
    (polar_code_star p A).val y ↔ Adjoint Q e f x y :=
  (polar_code_gate_read p (polar_code_one_read Q e) ax (polar_code_zero_read p)
    (polar_code_one_read Q e)).trans (rows_cut_star p (polar_code_radial ax))

theorem polar_code_neg_read (p : Spine Q e f o) (ax : A.val x) :
    (polar_code_neg p A).val y ↔ Plus Q e f x y o :=
  (polar_code_gate_read p (polar_code_zero_read p) (polar_code_one_read Q e) ax
    (polar_code_one_read Q e)).trans (rows_cut_sub p (zero_axis p.origin))

theorem polar_code_add_read (p : Spine Q e f o) (ax : A.val x) (byy : B.val y) :
    (polar_code_add p A B).val z ↔ Plus Q e f x y z := by
  obtain ⟨_,_,nn,_⟩ := (polar_code_neg p B).property
  exact (polar_code_gate_read p ax (polar_code_one_read Q e) nn (polar_code_one_read Q e)).trans
    (rows_cut_add p (polar_code_radial ax) ((polar_code_neg_read p byy).mp nn))

theorem polar_code_mul_read (p : Spine Q e f o) (ax : A.val x) (byy : B.val y) :
    (polar_code_mul p A B).val z ↔ Times Q e f x y z := by
  obtain ⟨_,_,jj,_⟩ := (polar_code_star p B).property
  exact (polar_code_gate_read p ax jj (polar_code_zero_read p) (polar_code_one_read Q e)).trans
    (rows_cut_times p (polar_code_radial ax) ((polar_code_star_read p byy).mp jj))

theorem polar_code_inv_read (p : Spine Q e f o) (ax : A.val x) (nx : x≠o) :
    (polar_code_inv p A).val y ↔ Times Q e f y x e := by
  obtain ⟨_,_,jj,_⟩ := (polar_code_star p A).property
  exact (polar_code_gate_read p (polar_code_one_read Q e) (polar_code_one_read Q e)
    (polar_code_zero_read p) jj).trans (rows_cut_inv p ((polar_code_star_read p ax).mp jj) nx)

theorem polar_code_inv_sharp (p : Spine Q e f o) (ax : A.val x) :
    (polar_code_inv p A).val y ↔ (Origin Q x ∧ Origin Q y) ∨ Projective.inverse Q e x y := by
  have E := polar_code_one_read Q e
  have Z := polar_code_zero_read p
  refine Iff.trans ?_ (rows_cut_inverse p (polar_code_radial ax)).symm
  constructor
  · intro h
    obtain ⟨j,_,jj,_⟩ := (polar_code_star p A).property
    exact ⟨j,(polar_code_gate_read p E ax Z E).mp jj,(polar_code_gate_read p E E Z jj).mp h⟩
  rintro ⟨_,u,v⟩
  exact (polar_code_gate_read p E E Z ((polar_code_gate_read p E ax Z E).mpr u)).mpr v

theorem polar_code_inv_zero (p : Spine Q e f o) :
    polar_code_eq (polar_code_inv p (polar_code_zero p)) (polar_code_zero p) :=
  ⟨o,(polar_code_inv_sharp p (polar_code_zero_read p)).mpr (.inl ⟨p.origin,p.origin⟩),
    polar_code_zero_read p⟩

theorem polar_code_congr (p : Spine Q e f o) {A' B' : polar_code_carrier Q e}
    (ea : polar_code_eq A A') (eb : polar_code_eq B B') :
    polar_code_eq (polar_code_star p A) (polar_code_star p A') ∧
    polar_code_eq (polar_code_neg p A) (polar_code_neg p A') ∧
    polar_code_eq (polar_code_inv p A) (polar_code_inv p A') ∧
    polar_code_eq (polar_code_add p A B) (polar_code_add p A' B') ∧
    polar_code_eq (polar_code_mul p A B) (polar_code_mul p A' B') := by
  have E := (polar_code_equivalence Q e).refl (polar_code_one Q e)
  have Z := (polar_code_equivalence Q e).refl (polar_code_zero p)
  have ja := polar_code_gate_respects p E ea Z E
  have jb := polar_code_gate_respects p E eb Z E
  have nb := polar_code_gate_respects p Z E eb E
  exact ⟨ja,polar_code_gate_respects p Z E ea E,polar_code_gate_respects p E E Z ja,
    polar_code_gate_respects p ea E nb E,polar_code_gate_respects p ea jb Z E⟩

#print axioms polar_code_star
#print axioms polar_code_neg
#print axioms polar_code_add
#print axioms polar_code_mul
#print axioms polar_code_inv
#print axioms polar_code_star_read
#print axioms polar_code_neg_read
#print axioms polar_code_add_read
#print axioms polar_code_mul_read
#print axioms polar_code_inv_read
#print axioms polar_code_inv_sharp
#print axioms polar_code_inv_zero
#print axioms polar_code_congr
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PolarCode
