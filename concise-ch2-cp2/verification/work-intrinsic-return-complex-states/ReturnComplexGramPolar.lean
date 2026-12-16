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

/-- The real coordinate of the scalar pairing is the sum of the two
    products on the signed line. -/
theorem cs_gram_dot (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (u : cs_state Q e f α) (v : cs_state Q e f β) :
    sd_eq (cs_mul Q e f o α (cs_conj Q e f o β)).1
      (mc_sum Q e f (sd_mul Q e f o α.1 β.1) (sd_mul Q e f o α.2 β.2)) := by
  have a := sd_neg_map h s nh (sd_left h s nh u.2) v.2
  exact sd_add sd_refl (sd_trans (sd_neg_congr a)
    (fun _ => mc_neg_neg s (sd_product h s nh u.2 v.2)))

theorem cs_gram_swap (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (u : cs_state Q e f α) (v : cs_state Q e f β) :
    sd_eq (cs_mul Q e f o α (cs_conj Q e f o β)).1
      (cs_mul Q e f o β (cs_conj Q e f o α)).1 :=
  sd_trans (cs_gram_dot h s nh u v)
    (sd_trans (sd_add (sd_comm h s nh u.1 v.1) (sd_comm h s nh u.2 v.2))
      (sd_symm (cs_gram_dot h s nh v u)))

theorem cs_gram_minus (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (u : cs_state Q e f α) (v : cs_state Q e f β) :
    sd_eq (cs_mul Q e f o α (cs_conj Q e f o (cs_neg Q e f o β))).1
      (mc_neg Q e f o (cs_mul Q e f o α (cs_conj Q e f o β)).1) := by
  have a := sd_neg_map h s nh (sd_left h s nh u.1) v.1
  have b := sd_neg_map h s nh (sd_left h s nh u.2) v.2
  have g := cs_neg_sum h s nh (sd_product h s nh u.1 v.1) (sd_product h s nh u.2 v.2)
  exact sd_trans (cs_gram_dot h s nh u (cs_neg_state s v))
    (sd_trans (sd_add a b)
      (sd_trans (sd_symm g) (sd_neg_congr (sd_symm (cs_gram_dot h s nh u v)))))

theorem cs_gram_neg_norm (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (u : cs_state Q e f α) :
    sd_eq (cs_norm Q e f o (cs_neg Q e f o α)) (cs_norm Q e f o α) :=
  sd_add (sd_neg_pair h s nh u.1 u.1) (sd_neg_pair h s nh u.2 u.2)

theorem cs_gram_star_norm (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (u : cs_state Q e f α) :
    sd_eq (cs_norm Q e f o (cs_conj Q e f o α)) (cs_norm Q e f o α) :=
  sd_add sd_refl (sd_neg_pair h s nh u.2 u.2)

/-- Distribute over the two coordinates of a sum in the adjoint slot. -/
theorem cs_gram_row (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (u : cs_state Q e f α) (v : cs_state Q e f β) (w : cs_state Q e f γ) :
    cs_eq (cs_mul Q e f o γ (cs_conj Q e f o (cs_add Q e f α β)))
      (cs_add Q e f (cs_mul Q e f o γ (cs_conj Q e f o α))
        (cs_mul Q e f o γ (cs_conj Q e f o β))) := by
  have a := cs_conj_state s u
  have b := cs_conj_state s v
  have move := cs_mul_congr h s nh w (cs_conj_state s (cs_add_state s u v))
    cs_refl (cs_star_add h s nh u v)
  exact cs_trans move (cs_trans (cs_mul_comm h s nh w (cs_add_state s a b))
    (cs_trans (cs_distrib h s nh a b w)
      (cs_add_congr (cs_mul_comm h s nh a w) (cs_mul_comm h s nh b w))))

/-- Polarization expressed with two copies of the mixed term. -/
theorem cs_gram_polar (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (u : cs_state Q e f α) (v : cs_state Q e f β)
    (dot : sd_eq (cs_mul Q e f o α (cs_conj Q e f o β)).1 U) :
    sd_eq (cs_norm Q e f o (cs_add Q e f α β))
      (mc_sum Q e f (cs_length Q e f o α β) (mc_sum Q e f U U)) := by
  have a := cs_add_state s u v
  have expand := cs_trans (cs_symm (cs_factor h s nh a))
    (cs_trans (cs_gram_row h s nh u v a)
      (cs_add_congr (cs_distrib h s nh u v (cs_conj_state s u))
        (cs_distrib h s nh u v (cs_conj_state s v))))
  have fixed := sd_state (cs_mul_state h s nh u (cs_conj_state s v)).1 dot
  have first := sd_add (Q:=Q) (e:=e) (f:=f) (cs_factor h s nh u).1
    (sd_trans (cs_gram_swap h s nh v u) dot)
  have second := sd_trans (sd_add (Q:=Q) (e:=e) (f:=f) dot (cs_factor h s nh v).1)
    (sd_commute s)
  exact sd_trans expand.1 (sd_trans (sd_add first second)
    (sd_shuffle s (cs_norm_pos h s nh u).1 fixed (cs_norm_pos h s nh v).1 fixed))

#print axioms cs_gram_dot
#print axioms cs_gram_swap
#print axioms cs_gram_minus
#print axioms cs_gram_neg_norm
#print axioms cs_gram_star_norm
#print axioms cs_gram_row
#print axioms cs_gram_polar
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
