import ReturnComplexPlane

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
variable {α β γ δ ε ζ : (X → Prop) × (X → Prop)}

/-- A scalar bounding the squared norm below one gives a strict bound
    on the real part, even when that part is not a represented point. -/
theorem cs_real_bound (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : cs_state Q e f α) (inside : cs_inside Q e f (cs_norm Q e f o α)) :
    cs_inside Q e f α.1 := by
  have p := s.1.spine
  have fo := adjoint_zero p
  have fe := adjoint_unit p
  obtain ⟨t,ub,te⟩ := inside
  obtain ⟨y,sy,yy⟩ := ge_root h s (lub_cone s (ub.2 o (cs_norm_pos h s nh u).2))
  have oy := lub_nonneg s sy
  have oe := lub_le s (lub_unit_positive s)
  have ye : NormLess Q e y e := by
    have eq := Range.sq_order p s.from_contact (cx_ab s) sy (lub_cone s oe) yy (p.unit_right fe.1)
    refine lub_lt s (eq.mp (lub_le s te)) ?_
    intro same
    subst y
    exact lub_absurd s te ((Range.sq_order p s.from_contact (cx_ab s) (lub_cone s oe) sy
      (p.unit_right fe.1) yy).mpr (norm_refl p fe.1))
  refine ⟨y,⟨norm_square_fixed p sy,?_⟩,ye⟩
  intro x ux
  rcases lub_total h s (mc_fixed u.1 ux) fo with xo|ox
  · exact norm_trans p s.from_contact xo oy
  have a : mc_pos Q e f o α.1 := ⟨u.1,mc_down s u.1 ux ox⟩
  have rx := (mc_fixed u.1 ux).1
  obtain ⟨b,xx⟩ := p.product rx rx
  have z := (sd_positive h s nh a a b).mpr ((pm_square_test s a ox xx).mp ux)
  have b' := pm_sum_above s (sd_square h s nh u.1) (sd_square h s nh u.2) b z
  exact (Range.sq_order p s.from_contact (cx_ab s) (lub_cone s ox) sy xx yy).mp (ub.2 b b')

theorem cs_positive_square (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : mc_state Q e f U) (ux : U x) (ox : NormLess Q e o x) :
    pm_live Q e o (sd_mul Q e f o U U) := by
  have p := s.1.spine
  have a := lub_le s ox
  have t : mc_pos Q e f o U := ⟨u,mc_down s u ux a⟩
  have r := (mc_fixed u ux).1
  obtain ⟨y,xx⟩ := p.product r r
  have n := lub_live s ox
  exact ⟨y,(sd_positive h s nh t t y).mpr ((pm_square_test s t a xx).mp ux),
    lub_lt s (pm_nonneg s a a xx) (fun eq => p.product_nonzero n n xx (eq ▸ p.origin))⟩

/-- The gap between the unit and a strict upper bound belongs to
    the real component of the reverse factor. -/
theorem cs_margin (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : cs_state Q e f α) (inside : cs_inside Q e f (cs_norm Q e f o α)) :
    pm_live Q e o (cs_norm Q e f o (cs_add Q e f (cs_one Q e f o) (cs_neg Q e f o α))) := by
  have p := s.1.spine
  have g := Seed.moves p.incidence p.moves
  have fe := adjoint_unit p
  obtain ⟨b,ub,be⟩ := cs_real_bound h s nh u inside
  obtain ⟨a,fa,ba⟩ := cx_mirror p ub.1
  obtain ⟨d,ae⟩ := g.sum_exists p.origin fa.1 fe.1
  have bd := add_chain p ba ae (g.commute p.origin (g.plus_zero fe.1 p.origin))
  have diff := mc_sum_state s (pm_unit_pos s).1 (mc_neg_state s u.1)
  have da : mc_sum Q e f (mc_point Q e f e) (mc_neg Q e f o α.1) d := mc_sum_intro s (pm_unit_pos s).1 (mc_neg_state s u.1)
    (norm_refl p fe.1) ⟨b,ub,g.commute p.origin ba⟩ (g.commute p.origin ae)
  obtain ⟨t,ut,ot⟩ := cs_positive_square h s nh diff da (hr_gap_pos s be bd)
  have v := cs_add_state s (cs_one_state s) (cs_neg_state s u)
  exact ⟨t,pm_sum_above s (sd_square h s nh v.1) (sd_square h s nh v.2) t ut,ot⟩

#print axioms cs_real_bound
#print axioms cs_positive_square
#print axioms cs_margin
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
