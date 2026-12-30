import RHBareInput
import RHSelfRecovery

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B R S N T : X → X → Prop}
variable {U V : X → X → X → Prop}


/-- Test a reversed reading against the second leg of a motion.
    The first leg takes a contact to x precisely at the read scale. -/
theorem shear_match (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (read : RawRead Q e y x a) (pair : sc_pair Q H G) (ux : H u x)
    (eb : H e b) : Q u y ↔ Contact.Row Q a b := by
  obtain ⟨i,yi⟩ := pair.2.1.1 y
  obtain ⟨j,ej⟩ := pair.2.1.1 e
  have bj := (pair.2.2 eb ej).mp loop
  have test := read.2.1 _ _ (repeat_paired.mpr (sc_swap sym pair)) i j yi ej
  have ab := (pair.1.2.2 eb a).mp (total_aligned_flip (frame_direction.mp read.1))
  exact ⟨fun h => ge_touch ab (sym _ _ (test.mp (sym _ _ ((pair.2.2 ux yi).mp h)))) bj,
    fun row => (pair.2.2 ux yi).mpr (sym _ _ (test.mpr (sym _ _ ((row j).mpr bj))))⟩

/-- The product acts by the raw reading before two directions
    separate points and before constructing a marked plane. -/
theorem shear_product (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o) (off : ¬ ∀ y, Contact.A Q e y)
    (read : RawRead Q e y x a) :
    ContactProduct Q x y p z ↔ am_mul Q e o a p z := by
  obtain ⟨v,pv⟩ := early_total sym loop run zero read.1 p
  have hit (t : X) : Q v t ↔ ∃ H G u i, Contact.Paired Q H G ∧ H u x ∧ H p i ∧ Q u y ∧ Q i t := by
    constructor
    · intro vt
      rcases (early_action sym loop run zero off).mp pv with ⟨_,zv⟩|⟨_,_,pair,ea,act⟩
      · exact (zv t vt).elim
      obtain ⟨u,ux⟩ := pair.1.2.1 x
      exact ⟨_,_,u,v,repeat_paired.mpr pair,ux,act,(shear_match sym loop read pair ux ea).mpr am_refl,vt⟩
    rintro ⟨_,_,u,i,q,ux,pi,uy,it⟩
    have pair := repeat_paired.mp q
    obtain ⟨b,eb⟩ := pair.1.1 e
    have ab := (shear_match sym loop read pair ux eb).mp uy
    have ai := early_mul_move sym loop run zero off (am_of pair eb pi) (am_rev ab) am_refl am_refl
    exact (early_single sym loop run zero off ai pv t).mp it
  exact ⟨fun h => early_mul_move sym loop run zero off pv am_refl am_refl
      (fun t => (hit t).trans (h t).symm),
    fun m t => (early_single sym loop run zero off m pv t).trans (hit t)⟩

theorem shear_hit (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (zero : Origin Q o) (off : ¬ ∀ y, Contact.A Q e y)
    (xy : Q x y) (p : X) : ContactProduct Q x y p p :=
  (shear_product sym loop ((raw_whole sym loop).mp whole).1 zero off
    ((raw_contact sym loop whole y x).mp (sym _ _ xy))).mpr am_one_left

theorem shear_blank (zero : Origin Q o) (x y : X) : ContactProduct Q x y o o := by
  intro t
  refine ⟨fun h => (zero t h).elim,?_⟩
  rintro ⟨_,_,_,_,pair,_,ov,_,vt⟩
  exact ((sc_origin (repeat_paired.mp pair) ov).mp zero t vt).elim

theorem shear_miss (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o) (quiet : Same Q y x o) (p : X) :
    ContactProduct Q x y p o := by
  intro t
  refine ⟨fun h => (zero t h).elim,?_⟩
  rintro ⟨_,_,_,_,q,ux,_,uy,_⟩
  have pair := repeat_paired.mp q
  obtain ⟨i,yi⟩ := pair.2.1.1 y
  have xi := (pair.2.2 ux yi).mp uy
  exact (zero i (((frame_directional sym).mpr quiet i (frame_direction.mpr
    ((pair.2.1.2.2 yi y).mp am_unit))).mp xi)).elim

#print axioms shear_match
#print axioms shear_product
#print axioms shear_hit
#print axioms shear_blank
#print axioms shear_miss
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
