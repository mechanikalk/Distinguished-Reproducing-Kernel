import RHZonalGrid
import RHZonalFirst
import RHZonalFactorUnique
import RHZonalClear

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool} {A B C E F G U V W Z : X × X}
variable {R S : (X × X) → (X × X) → Prop} {T : X → X → Prop}


/-- A band is recovered twice, by counting cells and by exact degree.
    The statement quantifies over all levels and all possible responses.
    There is no designated level, terminal index or enumeration. -/
def ZonalBands (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) :=
  ZonalFirst Q e o ∧
  (∀ l j a, ZRational Q e o l → ZCoeff Q e o l j a → ZRational Q e o a ∧ am_star Q e o a a) ∧
  (∀ n, rc_count Q e o n → ∃ l, ZGrid Q e o n l ∧ ZLabel Q e o n l ∧
      ZResponse Q e o K L l (ZCoeff Q e o l) ∧ ZDegree Q e o n (ZCoeff Q e o l) ∧
      (∀ m, ZGrid Q e o n m → m = l) ∧
      ∀ m A, Aligned Q e m → ZResponse Q e o K L m A → ZDegree Q e o n A →
        m = l ∧ ∀ j a, A j a ↔ ZCoeff Q e o l j a) ∧
  (∀ n l A, rc_count Q e o n → Aligned Q e l → ZResponse Q e o K L l A →
    (ZGrid Q e o n l ↔ ZDegree Q e o n A)) ∧
  (∀ j n l m, rc_count Q e o j → rc_count Q e o n → ZLabel Q e o j l → ZLabel Q e o n m →
    (Within Q e o j n ↔ Within Q e o l m)) ∧
  (∀ n l, rc_count Q e o n → ZLabel Q e o n l →
    (∀ j a, rc_count Q e o j → Within Q e o j n →
      (ZCoeff Q e o l j a ↔ ZFactorFormula Q e o n j a)) ∧
    (∀ j a, ZCoeff Q e o l j a → (¬ SameRow Q a o ↔ Within Q e o j n)) ∧
    ∃ d, rc_count Q e o d ∧ ¬ SameRow Q d o ∧
      ∀ j a, ZCoeff Q e o l j a → ∃ x, Whole Q e o x ∧ am_mul Q e o d a x) ∧
  (∀ l, Aligned Q e l → ((∃ j a, ZCoeff Q e o l j a ∧ SameRow Q a o) ↔
      ∃ n, rc_count Q e o n ∧ ZLabel Q e o n l ∧
        (∀ m, rc_count Q e o m → ZLabel Q e o m l → m = n) ∧
        ∀ j a, ZCoeff Q e o l j a → (SameRow Q a o ↔ ¬ Within Q e o j n)))

theorem zonal_bands (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    ZonalBands Q e o K L :=
  ⟨zonal_first w,fun _ _ _ hl path => ⟨zcoeff_rational w hl path,zr_real w (zcoeff_rational w hl path)⟩,
    fun _ => zonal_grid_response w pin k' l',
    fun _ _ _ => zonal_grid_degree w pin k' l',fun _ _ _ _ => zlabel_within w pin,
    fun _ _ hn label => ⟨fun _ _ => zcoeff_factor_iff w pin hn label,
      fun _ _ => zcoeff_support w pin hn label,zcoeff_denominator w pin hn label⟩,
    fun _ => zcoeff_terminates w pin⟩

#print axioms ZonalBands
#print axioms zonal_bands
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
