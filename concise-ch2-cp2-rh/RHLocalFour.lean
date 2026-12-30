import RHContactDirections

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.Double
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
open Concise.ClaudeModel Concise.ClaudeModel.Fld


/-- Two orthogonal copies of the same Hermitian plane. -/
abbrev Vec (F : Type) := Pt F × Pt F

variable {F : Type} [Fld F]

noncomputable def e4 : Vec F := (pe,po)
noncomputable def f4 : Vec F := (pf,po)
noncomputable def zero4 : Vec F := (po,po)

noncomputable def scale (a : F) (x : Vec F) : Vec F := (sm a x.1,sm a x.2)
noncomputable def add (x y : Vec F) : Vec F := (ad x.1 y.1,ad x.2 y.2)

noncomputable def h4 (x y : Vec F) : F := h x.1 y.1 + h x.2 y.2
def rel (x y : Vec F) := h4 x y = 𝟙

omit [Fld F] in
theorem veq {x y : Vec F} (u : x.1 = y.1) (v : x.2 = y.2) : x = y := by
  cases x
  cases y
  exact pair_eq u v

theorem scale_one (x : Vec F) : scale 𝟙 x = x :=
  veq (pair_eq (one_mul _) (one_mul _)) (pair_eq (one_mul _) (one_mul _))

theorem scale_zero (x : Vec F) : scale 𝟘 x = zero4 :=
  veq (pair_eq (zero_mul _) (zero_mul _)) (pair_eq (zero_mul _) (zero_mul _))

theorem scale_mul (a b : F) (x : Vec F) : scale a (scale b x) = scale (a * b) x :=
  veq (pair_eq (mulA _ _ _).symm (mulA _ _ _).symm)
    (pair_eq (mulA _ _ _).symm (mulA _ _ _).symm)

theorem h4_zero (x : Vec F) : h4 zero4 x = 𝟘 := by fring [h4,h,zero4,po]
theorem h4_scale (a : F) (x y : Vec F) : h4 (scale a x) y = a * h4 x y := by
  change h (sm a x.1) y.1 + h (sm a x.2) y.2 = _
  rw [h_sm_left,h_sm_left]
  exact (mulD _ _ _).symm

theorem h4_scale_right (a : F) (x y : Vec F) : h4 x (scale a y) = a† * h4 x y := by
  change h x.1 (sm a y.1) + h x.2 (sm a y.2) = _
  rw [h_sm_right,h_sm_right]
  exact (mulD _ _ _).symm

theorem h4_add (x y z : Vec F) : h4 (add x y) z = h4 x z + h4 y z := by
  fring [h4,h,add,ad]

theorem h4_add_right (x y z : Vec F) : h4 z (add x y) = h4 z x + h4 z y := by
  fring [h4,h,add,ad]

theorem h4_swap (x y : Vec F) : h4 y x = (h4 x y)† := by fring [h4,h]

/-- The two nonnegative summands are themselves norms. Anisotropy
    on a pair of scalars therefore detects all four coordinates. -/
theorem h4_definite {x : Vec F} (z : h4 x x = 𝟘) : x = zero4 := by
  obtain ⟨a,ha⟩ := Fld.pyth x.1.1 x.1.2
  obtain ⟨b,hb⟩ := Fld.pyth x.2.1 x.2.2
  have za : a * a† = h x.1 x.1 := ha
  have zb : b * b† = h x.2 x.2 := hb
  have zz := Fld.aniso a b (show a * a† + b * b† = 𝟘 by rw [za,zb]; exact z)
  have part (u : Pt F) (t : F) (p : t * t† = h u u) (q : t = 𝟘) : u = po := by
    rw [q,zero_mul] at p
    have eq := Fld.aniso u.1 u.2 p.symm
    exact pair_eq eq.1 eq.2
  exact veq (part _ _ za zz.1) (part _ _ zb zz.2)

theorem symmetric (x y : Vec F) (xy : rel x y) : rel y x :=
  (h4_swap x y).trans ((congrArg Fld.conj (show h4 x y = 𝟙 from xy)).trans cj1)

theorem loop : rel (e4 : Vec F) e4 := by
  unfold rel
  fring [h4,h,e4,pe,po]

theorem transverse : rel (f4 : Vec F) f4 := by
  unfold rel
  fring [h4,h,f4,pf,po]

theorem orthogonal : h4 (e4 : Vec F) f4 = 𝟘 := by fring [h4,h,e4,f4,pe,pf,po]

#print axioms Vec
#print axioms e4
#print axioms f4
#print axioms zero4
#print axioms scale
#print axioms add
#print axioms h4
#print axioms rel
#print axioms veq
#print axioms scale_one
#print axioms scale_zero
#print axioms scale_mul
#print axioms h4_zero
#print axioms h4_scale
#print axioms h4_scale_right
#print axioms h4_add
#print axioms h4_add_right
#print axioms h4_swap
#print axioms h4_definite
#print axioms symmetric
#print axioms loop
#print axioms transverse
#print axioms orthogonal

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.Double
