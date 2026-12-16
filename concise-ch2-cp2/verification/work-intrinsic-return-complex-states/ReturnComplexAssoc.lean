import ReturnComplexDist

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

/-- Expand a row multiplied on the right, putting all triple products
    in the form a(bc). -/
theorem cs_ax_add_r (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (a : mc_state Q e f A₁) (b : mc_state Q e f B₁)
    (c : mc_state Q e f A₂) (d : mc_state Q e f B₂) (w : mc_state Q e f W) :
    sd_eq (sd_mul Q e f o (mc_sum Q e f (sd_mul Q e f o A₁ A₂)
        (sd_mul Q e f o B₁ B₂)) W)
      (mc_sum Q e f (sd_mul Q e f o A₁ (sd_mul Q e f o A₂ W))
        (sd_mul Q e f o B₁ (sd_mul Q e f o B₂ W))) :=
  sd_trans (sd_distrib h s nh (sd_product h s nh a c) (sd_product h s nh b d) w)
    (sd_add (sd_assoc h s nh a c w) (sd_assoc h s nh b d w))

theorem cs_ax_sub_r (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (a : mc_state Q e f A₁) (b : mc_state Q e f B₁)
    (c : mc_state Q e f A₂) (d : mc_state Q e f B₂) (w : mc_state Q e f W) :
    sd_eq (sd_mul Q e f o (mc_sum Q e f (sd_mul Q e f o A₁ A₂)
        (mc_neg Q e f o (sd_mul Q e f o B₁ B₂))) W)
      (mc_sum Q e f (sd_mul Q e f o A₁ (sd_mul Q e f o A₂ W))
        (mc_neg Q e f o (sd_mul Q e f o B₁ (sd_mul Q e f o B₂ W)))) := by
  have bd := sd_product h s nh b d
  have move := sd_neg_map (G:=fun T => sd_mul Q e f o T W) h s nh (sd_right h s nh w) bd
  exact sd_trans (sd_distrib h s nh (sd_product h s nh a c) (mc_neg_state s bd) w)
    (sd_add (sd_assoc h s nh a c w) (sd_trans move (sd_neg_congr (sd_assoc h s nh b d w))))

/-- Expansion on the other side uses the recovered additive map. -/
theorem cs_ax_add_l (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (u : mc_state Q e f U) (v : mc_state Q e f V) (w : mc_state Q e f W) :
    sd_eq (sd_mul Q e f o U (mc_sum Q e f V W))
      (mc_sum Q e f (sd_mul Q e f o U V) (sd_mul Q e f o U W)) :=
  sd_symm ((sd_left h s nh u).2 v w (mc_sum_state s v w) sd_refl)

theorem cs_ax_sub_l (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (u : mc_state Q e f U) (v : mc_state Q e f V) (w : mc_state Q e f W) :
    sd_eq (sd_mul Q e f o U (mc_sum Q e f V (mc_neg Q e f o W)))
      (mc_sum Q e f (sd_mul Q e f o U V) (mc_neg Q e f o (sd_mul Q e f o U W))) :=
  sd_trans (cs_ax_add_l h s nh u v (mc_neg_state s w))
    (sd_add sd_refl (sd_neg_map h s nh (sd_left h s nh u) w))

/-- The real and imaginary coordinates use the same four-term
    interchange. The second row in each interchange is reversed. -/
theorem cs_assoc (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (u : cs_state Q e f α) (v : cs_state Q e f β) (w : cs_state Q e f γ) :
    cs_eq (cs_mul Q e f o (cs_mul Q e f o α β) γ)
      (cs_mul Q e f o α (cs_mul Q e f o β γ)) := by
  have cx := sd_product h s nh v.1 w.1
  have dx := sd_product h s nh v.2 w.1
  have cy := sd_product h s nh v.1 w.2
  have dy := sd_product h s nh v.2 w.2
  constructor
  · have acx := sd_product h s nh u.1 cx
    have bdx := sd_product h s nh u.2 dx
    have ady := sd_product h s nh u.1 dy
    have bcy := sd_product h s nh u.2 cy
    have neg₁ := sd_trans (sd_neg_congr (cs_ax_add_r h s nh u.1 u.2 v.2 v.1 w.2))
      (cs_neg_sum h s nh ady bcy)
    have neg₂ := sd_trans (sd_neg_congr (cs_ax_add_l h s nh u.2 cy dx))
      (cs_neg_sum h s nh bcy bdx)
    have rearrange := sd_shuffle s acx (mc_neg_state s bdx) (mc_neg_state s ady) (mc_neg_state s bcy)
    exact sd_trans (sd_add (cs_ax_sub_r h s nh u.1 u.2 v.1 v.2 w.1) neg₁)
      (sd_trans rearrange (sd_add (sd_symm (cs_ax_sub_l h s nh u.1 cx dy))
        (sd_trans (sd_commute s) (sd_symm neg₂))))
  have rearrange := sd_shuffle s (sd_product h s nh u.1 cy)
    (mc_neg_state s (sd_product h s nh u.2 dy))
    (sd_product h s nh u.1 dx) (sd_product h s nh u.2 cx)
  exact sd_trans (sd_add (cs_ax_sub_r h s nh u.1 u.2 v.1 v.2 w.2)
      (cs_ax_add_r h s nh u.1 u.2 v.2 v.1 w.1))
    (sd_trans rearrange (sd_add (sd_symm (cs_ax_add_l h s nh u.1 cy dx))
      (sd_trans (sd_commute s) (sd_symm (cs_ax_sub_l h s nh u.2 cx dy)))))

#print axioms cs_ax_add_r
#print axioms cs_ax_sub_r
#print axioms cs_ax_add_l
#print axioms cs_ax_sub_l
#print axioms cs_assoc
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
