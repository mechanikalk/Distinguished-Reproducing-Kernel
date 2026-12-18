import RHZonalDifference
import RHZonalSymbol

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


/-- Both signs of the same projective reading. The determinant,
    radial symbol and density use the actual inverse metric. -/
def ZonalGeometry (Q : X → X → Prop) (e o f : X) :=
  (∀ sign x, ¬ hs_pair Q e o sign e x e x o →
    ∃ q t, (∀ i j, hs_read Q e o sign e x e o i j ↔ i = q ∧ j = t) ∧
      ∃ s a d b h m v z c y j u S r k p l,
      ap_value Q e o x x s ∧ hs_sign Q o sign s a ∧ IntrinsicSum Q e a d ∧
      ¬ SameRow Q d o ∧ IntrinsicSum Q q t e ∧ am_mul Q e o d t e ∧ am_mul Q e o d q a ∧
      am_mul Q e o t t b ∧ hs_sign Q o sign b h ∧ ¬ SameRow Q h o ∧
      (∃ i, am_mul Q e o d h i ∧ hs_sign Q o sign t i) ∧
      hs_cube Q e o t m ∧ PlaneDet Q e o f (ChartMetric Q e o sign x x) m ∧
      PlaneDet Q e o f (FirstResponse Q e o sign x x) m ∧
      am_mul Q e o q b v ∧ hs_sign Q o sign v z ∧ am_mul Q e o s m z ∧ am_mul Q e o q h z ∧
      am_mul Q e o d d c ∧ ChartBack Q e o sign x x x y ∧ ChartMetric Q e o sign x x y x ∧
      am_mul Q e o c x y ∧ am_mul Q e o h h j ∧ ap_value Q e o y x u ∧
      am_mul Q e o s c u ∧ am_mul Q e o u j S ∧ am_mul Q e o q t r ∧ hs_sign Q o sign r S ∧
      am_mul Q e o q q k ∧ am_mul Q e o k t p ∧ hs_sign Q o sign p l ∧ am_mul Q e o q S l) ∧
  (∀ sign x y q t r v, hs_read Q e o sign e x e o q t → hs_read Q e o sign e y e o r v →
    ∃ s u d g j z p h n k, ap_value Q e o x x s ∧ ap_value Q e o y y u ∧
      hs_pair Q e o sign e x e x d ∧ hs_pair Q e o sign e y e y g ∧
      IntrinsicSum Q s j u ∧ IntrinsicSum Q q z r ∧ am_mul Q e o t v p ∧
      hs_sign Q o sign p h ∧ ¬ SameRow Q h o ∧ am_mul Q e o h j z ∧
      am_mul Q e o d g n ∧ hs_sign Q o sign j k ∧ am_mul Q e o n z k ∧
      (SameRow Q s u ↔ SameRow Q q r)) ∧
  (∀ y, ∃ R, hs_defined Q e R ∧ hs_preserves Q e o true R ∧ ChartPart Q e o R y o ∧
      ∀ x, ((∃ u, ChartPart Q e o R x u) ↔ ¬ hs_pair Q e o true e x e y o) ∧
        ∀ u, ChartPart Q e o R x u → ∀ q t,
          hs_read Q e o true e x e y q t ↔ hs_read Q e o true e u e o q t) ∧
  (∀ y, rball Q e o y → ∃ R, hs_defined Q e R ∧ hs_preserves Q e o false R ∧ ChartPart Q e o R y o ∧
      ∀ x, rball Q e o x → ∃ u, ChartPart Q e o R x u ∧ rball Q e o u ∧
        ∀ q t, hs_read Q e o false e x e y q t ↔ hs_read Q e o false e u e o q t)

theorem zonal_geometry (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e) :
    ZonalGeometry Q e o f := by
  refine ⟨?_,fun _ _ _ _ _ _ _ => zonal_difference_total w,zonal_compact_center w,
    fun _ => zonal_ball_center w⟩
  intro sign x live
  obtain ⟨q,t,read⟩ := radial_exists w live
  exact ⟨q,t,hs_exact_read_unique w pin read,zonal_symbol w read⟩

#print axioms ZonalGeometry
#print axioms zonal_geometry
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
