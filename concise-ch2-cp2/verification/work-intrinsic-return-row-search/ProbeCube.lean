import TrackOrbit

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

variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
variable {L : X → X → X → Prop}

variable {p q r s n g : X}

open Concise.ContactInput

/-- The cube of the doubled unit is strictly above it. -/
theorem pc_two_lt (w : rw_marked Q e o f M D P) (ee : IntrinsicSum Q e e d)
    (dd : cq_cube Q e o d c) : ro_less Q e o d c :=
  (cq_grow w (trq_two w ee) dd).1 (trq_rise w ee)

/-- Every threshold below the cube of the doubled unit can be passed
    by cubing sufficiently large readings below the doubled unit.
    For positive z one step toward z from d gives q with z < q³ and q < d.
    This uses two square roots and does not require a cube root of z. -/
theorem pc_below (w : rw_marked Q e o f M D P) (ee : IntrinsicSum Q e e d)
    (dd : cq_cube Q e o d c) (sz : am_star Q e o z z) (zc : ro_less Q e o z c) :
    ∃ q, am_star Q e o q q ∧ ro_less Q e o q d ∧
      ∀ {a b : X}, ro_positive Q e o a → ro_less Q e o q a → ro_less Q e o a d →
        cq_cube Q e o a b → ro_less Q e o z b := by
  have pd := trq_two w ee
  have od := (ro_pos_iff w).mp pd
  rcases ro_total w am_star_zero sz with r|l|g
  · refine ⟨o,am_star_zero,od,?_⟩
    intro a b pa _ _ ab
    exact ro_lt_rows w ((ro_pos_iff w).mp (cq_pos w pa ab)) r am_refl
  · obtain ⟨q,u,pq,qu,_,down⟩ := cq_step w ((ro_pos_iff w).mpr l) pd dd
    obtain ⟨qd,zu⟩ := down zc
    refine ⟨q,ro_self w pq.1,qd,?_⟩
    intro a b pa qa _ ab
    exact ro_trans w zu (cq_strict w pq pa qu ab qa)
  refine ⟨o,am_star_zero,od,?_⟩
  intro a b pa _ _ ab
  exact ro_trans w g ((ro_pos_iff w).mp (cq_pos w pa ab))

/-- The second cubing crosses the doubled unit even at the first step.
    The first cube a is above y, so d ≤ xd = ya < a·a². -/
theorem pc_gap (w : rw_marked Q e o f M D P) (ee : IntrinsicSum Q e e d)
    (hx : trq_orbit Q e o d x) (xy : trq_move Q e o d x y)
    (ya : cq_cube Q e o y a) (ab : cq_cube Q e o a b) : ro_less Q e o d b := by
  have pd := trq_two w ee
  obtain ⟨px,ex,grow⟩ := trq_grow w ee hx
  have ey := trq_le_lt w (ro_unit w) px ex (grow y xy)
  obtain ⟨_,py,a',v,ya',yv,xv⟩ := xy
  have pa := cq_pos w py ya
  have l := (cq_grow w py ya).1 ey
  obtain ⟨u,aa,au⟩ := ab
  have m := (ro_dilate w pa (am_one_right w (cq_axis w pa)) aa).mp (ro_trans w ey l)
  have yv' := am_move w yv am_refl (cq_agree w ya' ya am_refl) am_refl
  have vb := cq_mul_lt w py (ro_times w pa pa aa) l m yv' au
  have rd := cq_axis w pd
  exact trq_le_lt w pd (ro_times w px pd xv)
    (fun lt => ex ((ro_dilate w pd (ah_reverse w rd xv) (am_one_right w rd)).mpr lt)) vb

#print axioms pc_two_lt
#print axioms pc_below
#print axioms pc_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
