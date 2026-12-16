import OrderedSplitOps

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

variable {A B C D I T U V W Z : polar_code_carrier Q e}

/-- The scalar norm is the sum of the squares of the two fixed
    components. Off the origin the same sum gives their denominator. -/
theorem ordered_split_norm (p : Spine Q e f o) (ab : Abelian Q e f)
    (ph : ordered_phase p I) (x : ordered_split_pair p I T A B) :
    let mul := polar_code_mul p
    let inv := polar_code_inv p
    let n := polar_code_add p (mul A A) (mul B B)
    eqc (mul T (polar_code_star p T)) n ∧
      (eqc n (polar_code_zero p) ↔ eqc T (polar_code_zero p)) ∧
      (¬ eqc T (polar_code_zero p) →
        ordered_split_pair p I (inv T) (mul (inv n) A) (mul (inv n) (polar_code_neg p B))) := by
  intro mul inv n
  obtain ⟨_,_,ii,_⟩ := I.property
  obtain ⟨_,_,tt,_⟩ := T.property
  obtain ⟨_,_,aa,_⟩ := A.property
  obtain ⟨_,_,bb,_⟩ := B.property
  have ct := (ordered_split_read p ii tt aa bb).mp x
  have axis := ordered_split_axis p ii ph
  obtain ⟨_,_,norm,_⟩ := ct.norm_value p
  obtain ⟨_,ad,prod⟩ := ct.norm p ab axis norm
  have orig := ct.norm_origin p (fun _ _ _ h => ab h) axis norm
  obtain ⟨_,_,u,v,sum⟩ := norm
  have nn := (polar_code_add_read p ((polar_code_mul_read p aa aa).mpr u)
    ((polar_code_mul_read p bb bb).mpr v)).mpr sum
  have zero := polar_code_zero_read p
  refine ⟨⟨_,(polar_code_mul_read p tt ((polar_code_star_read p tt).mpr ad)).mpr prod,nn⟩,
    (polar_code_iff nn zero).trans (orig.trans (polar_code_iff tt zero).symm),?_⟩
  intro ne
  have nx := fun hx => ne ((polar_code_iff tt zero).mpr hx)
  have nz := fun hz => nx (orig.mp hz)
  obtain ⟨_,_,_,cy,⟨nu,_,nv,_,oz,bs⟩,_,yx,_⟩ :=
    ct.inverse p ab axis ⟨_,_,u,v,sum⟩ (fun h => nx (p.pin h))
  obtain ⟨_,_,dd,_⟩ := (inv n).property
  have dn := (polar_code_inv_read p nn nz).mp dd
  have neg := (polar_code_neg_read p bb).mpr (p.pin oz ▸ bs)
  exact (ordered_split_read p ii ((polar_code_inv_read p tt nx).mpr yx)
    ((polar_code_mul_read p dd aa).mpr (p.inverse_undo dn nu))
    ((polar_code_mul_read p dd neg).mpr (p.inverse_undo dn nv))).mpr cy

variable {J : polar_code_carrier (Links K) e}

/-- Equality of the two readings detects exactly equality of codes. -/
theorem ordered_split_faithful (r : ReturnsAt K e f o) (ph : ordered_phase r.spine J)
    (T U : Rc) :
    let coords := ordered_split_coordinates r.spine J
    ordered_eq2 (coords T) (coords U) ↔ eqc T U := by
  intro coords
  have p := r.spine
  have R := polar_code_equivalence (Links K) e
  obtain ⟨ta,tb,t⟩ := (ordered_split_unique r ph T).1
  obtain ⟨ua,ub,u⟩ := (ordered_split_unique r ph U).1
  constructor
  · rintro ⟨ha,hb⟩
    exact R.trans (R.symm t) (R.trans (polar_code_sum p ha (polar_code_prod p (R.refl _) hb)) u)
  intro h
  exact (ordered_split_characterize p (geometry r).2.2.1 ph T _ _).mp ⟨ua,ub,R.trans u (R.symm h)⟩

/-- All operations below use the same phase and the same callable
    pair of coordinates. The inverse identity is for nonzero inputs. -/
theorem ordered_split_laws (r : ReturnsAt K e f o) (ph : ordered_phase r.spine J)
    (T U : Rc) :
    let p := r.spine
    let coords := ordered_split_coordinates p J
    let a := (coords T).1
    let b := (coords T).2
    let c := (coords U).1
    let d := (coords U).2
    let add := polar_code_add p
    let mul := polar_code_mul p
    let neg := polar_code_neg p
    let star := polar_code_star p
    let inv := polar_code_inv p
    let n := add (mul a a) (mul b b)
    eqc (star a) a ∧ eqc (star b) b ∧ eqc (add a (mul J b)) T ∧
    ordered_eq2 (coords (star T)) (a,neg b) ∧
    ordered_eq2 (coords (add T U)) (add a c,add b d) ∧
    ordered_eq2 (coords (mul T U)) (add (mul a c) (neg (mul b d)),add (mul a d) (mul b c)) ∧
    eqc (mul T (star T)) n ∧ (eqc n (polar_code_zero p) ↔ eqc T (polar_code_zero p)) ∧
    (¬ eqc T (polar_code_zero p) →
      ordered_eq2 (coords (inv T)) (mul (inv n) a,mul (inv n) (neg b))) := by
  intro p coords a b c d add mul neg star inv n
  have t := (ordered_split_unique r ph T).1
  have u := (ordered_split_unique r ph U).1
  have ab : Abelian (Links K) e f := (geometry r).2.2.1
  have read := ordered_split_characterize p ab ph
  obtain ⟨norm,zero,recip⟩ := ordered_split_norm p ab ph t
  exact ⟨t.1,t.2.1,t.2.2,(read _ _ _).mp (ordered_split_star r ph t),
    (read _ _ _).mp (ordered_split_add p t u),(read _ _ _).mp (ordered_split_mul p ab ph t u),
    norm,zero,fun h => (read _ _ _).mp (recip h)⟩

#print axioms ordered_split_norm
#print axioms ordered_split_faithful
#print axioms ordered_split_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Ordered
