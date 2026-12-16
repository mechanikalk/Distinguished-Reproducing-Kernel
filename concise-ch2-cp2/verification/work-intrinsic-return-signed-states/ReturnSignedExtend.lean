import ReturnSignedLift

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

theorem sd_eval (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (g : sd_map Q e f (mc_pos Q e f o) G) (u : mc_state Q e f U) (r₁ : sd_rep Q e f o U A₁ B₁) :
    sd_eq (sd_extend Q e f o G U) (mc_sum Q e f (G A₁) (mc_neg Q e f o (G B₁))) := by
  intro x
  constructor
  · rintro ⟨A,B,d,hit⟩
    exact (sd_independent h s nh g u d r₁ x).mp hit
  exact fun hit => ⟨_,_,r₁,hit⟩

theorem sd_image (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (g : sd_map Q e f (mc_pos Q e f o) G) (u : mc_state Q e f U) :
    mc_state Q e f (sd_extend Q e f o G U) := by
  obtain ⟨_,_,a⟩ := sd_split h s u
  exact sd_state (mc_sum_state s (g.1 a.1) (mc_neg_state s (g.1 a.2.1)))
    (sd_symm (sd_eval h s nh g u a))

theorem sd_equation (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (g : sd_map Q e f (mc_pos Q e f o) G) (u : mc_state Q e f U) (r₁ : sd_rep Q e f o U A₁ B₁) :
    sd_eq (mc_sum Q e f (sd_extend Q e f o G U) (G B₁)) (G A₁) :=
  sd_trans (sd_add (sd_eval h s nh g u r₁) sd_refl) (sd_remove h s nh (g.1 r₁.1) (g.1 r₁.2.1))

theorem sd_agree (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (g : sd_map Q e f (mc_pos Q e f o) G) (u : mc_pos Q e f o U) : sd_eq (sd_extend Q e f o G U) (G U) := by
  have zero := pm_zero_pos s
  have eq : sd_eq (mc_sum Q e f U (mc_point Q e f o)) U := fun _ => mc_sum_zero s u.1
  exact sd_add_cancel h s nh (sd_image h s nh g u.1) (g.1 u) (g.1 zero)
    (sd_trans (sd_equation h s nh g u.1 ⟨u,zero,eq⟩) (sd_symm (g.2 u zero u eq)))

theorem sd_extend_map (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (g : sd_map Q e f (mc_pos Q e f o) G) :
    sd_map Q e f (mc_state Q e f) (sd_extend Q e f o G) := by
  refine ⟨fun u => sd_image h s nh g u,?_⟩
  intro U V W u v w sum
  obtain ⟨A,B,a⟩ := sd_split h s u
  obtain ⟨C,D,b⟩ := sd_split h s v
  have pair := sd_pair_sum s u v a b
  have rw' : sd_rep Q e f o W (mc_sum Q e f A C) (mc_sum Q e f B D) :=
    ⟨pair.1,pair.2.1,sd_trans (sd_add (sd_symm sum) sd_refl) pair.2.2⟩
  have fu := sd_image h s nh g u
  have fv := sd_image h s nh g v
  have fb := g.1 a.2.1
  have fd := g.1 b.2.1
  apply sd_add_cancel h s nh (mc_sum_state s fu fv) (sd_image h s nh g w) (mc_sum_state s fb fd)
  have k := sd_trans (sd_shuffle s fu fv fb fd)
    (sd_add (sd_equation h s nh g u a) (sd_equation h s nh g v b))
  have l := g.2 a.1 b.1 pair.1 sd_refl
  have r := g.2 a.2.1 b.2.1 pair.2.1 sd_refl
  exact sd_trans (sd_trans k l) (sd_symm (sd_trans (sd_add sd_refl r) (sd_equation h s nh g w rw')))

/-- Additive maps agreeing on the positive cone agree everywhere. -/
theorem sd_unique (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (g : sd_map Q e f (mc_state Q e f) G) (j : sd_map Q e f (mc_state Q e f) G')
    (same : ∀ {A}, mc_pos Q e f o A → sd_eq (G A) (G' A)) (u : mc_state Q e f U) : sd_eq (G U) (G' U) := by
  obtain ⟨A,B,r⟩ := sd_split h s u
  have a := r.1.1
  have b := r.2.1.1
  apply sd_add_cancel h s nh (g.1 u) (j.1 u) (g.1 b)
  exact sd_trans (sd_trans (g.2 u b a r.2.2) (same r.1))
    (sd_symm (sd_trans (sd_add sd_refl (same r.2.1)) (j.2 u b a r.2.2)))

#print axioms sd_eval
#print axioms sd_image
#print axioms sd_equation
#print axioms sd_agree
#print axioms sd_extend_map
#print axioms sd_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
