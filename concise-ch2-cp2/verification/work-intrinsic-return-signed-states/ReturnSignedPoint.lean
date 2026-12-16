import ReturnSignedRing

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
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
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}


variable {L : X → X → X → Prop}
variable {s n g : X}


variable {A B : X → X → X → X → Prop} {r q : X}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}
variable {V W Z P H J A₁ B₁ A₂ B₂ : X → Prop}
variable {G G' : (X → Prop) → X → Prop}

/-- An additive map that multiplies all nonnegative principal states by
    a fixed scalar does the same on the entire self-adjoint line. -/
theorem sd_point_map (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (g : sd_map Q e f (mc_state Q e f) G) (fx : Adjoint Q e f x x)
    (pos : ∀ a b, NormBelow Q e f o a → Times Q e f x a b →
      sd_eq (G (mc_point Q e f a)) (mc_point Q e f b))
    (fy : Adjoint Q e f y y) (xy : Times Q e f x y z) :
    sd_eq (G (mc_point Q e f y)) (mc_point Q e f z) := by
  have p := s.1.spine
  have fo := adjoint_zero p
  rcases lub_total h s fo fy with oy|yo
  · exact pos _ _ oy xy
  obtain ⟨a,fa,ya⟩ := cx_mirror p fy
  have oo := (Seed.moves p.incidence p.moves).plus_zero fo.1 p.origin
  have oa := (mc_neg_compare s ya oo).mp yo
  obtain ⟨b,xb⟩ := p.product fx.1 fa.1
  have fz := fx.product p fy xy (cx_ab s xy)
  have fb := fx.product p fa xb (cx_ab s xb)
  have zb := p.left_dist ya xy xb (p.times_zero_right fx.1)
  have py := mc_principal s fy
  have sum := g.2 py (mc_principal s fa) (mc_principal s fo) (fun _ => mc_sum_point s fy fa ya)
  apply sd_add_cancel h s nh (g.1 py) (mc_principal s fz) (mc_principal s fb)
  exact sd_trans (sd_add sd_refl (sd_symm (pos a b oa xb)))
    (sd_trans sum (sd_trans (sd_zero_map h s nh g) (fun _ => (mc_sum_point s fz fb zb).symm)))

/-- Multiplication of principal states extends the recovered product
    for arbitrary signs in both arguments. -/
theorem sd_point (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (fx : Adjoint Q e f x x) (fy : Adjoint Q e f y y) (xy : Times Q e f x y z) :
    sd_eq (sd_mul Q e f o (mc_point Q e f x) (mc_point Q e f y)) (mc_point Q e f z) := by
  apply sd_point_map h s nh (sd_left h s nh (mc_principal s fx)) fx _ fy xy
  intro a b oa xa
  have pa := mc_pos_point s oa
  apply sd_point_map (G := fun U => sd_mul Q e f o U (mc_point Q e f a))
    h s nh (sd_right h s nh pa.1) (mc_right s (adjoint_zero s.1.spine) oa) _ fx (cx_ab s xa)
  intro i j oi ai
  exact sd_trans (sd_positive h s nh (mc_pos_point s oi) pa)
    (fun _ => pm_point s oi oa (cx_ab s ai))

theorem sd_point_iff (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (fx : Adjoint Q e f x x) (fy : Adjoint Q e f y y) (fz : Adjoint Q e f z z) :
    Times Q e f x y z ↔
      sd_eq (sd_mul Q e f o (mc_point Q e f x) (mc_point Q e f y)) (mc_point Q e f z) := by
  refine ⟨sd_point h s nh fx fy,?_⟩
  intro represent
  have p := s.1.spine
  obtain ⟨c,xy⟩ := p.product fx.1 fy.1
  have same := sd_trans (sd_symm (sd_point h s nh fx fy xy)) represent
  have eq := norm_antisymm p ((same c).mp (norm_refl p (product_axis xy)))
    ((same z).mpr (norm_refl p fz.1))
  exact eq ▸ xy

#print axioms sd_point_map
#print axioms sd_point
#print axioms sd_point_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
