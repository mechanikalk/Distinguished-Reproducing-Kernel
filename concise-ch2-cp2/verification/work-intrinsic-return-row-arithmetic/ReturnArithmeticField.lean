import ReturnArithmeticForm
import ReturnArithmeticCommutative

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
theorem ah_comm (w : rw_marked Q e o f M D P)
    (ab : am_mul Q e o a b c) (ba : am_mul Q e o b a d) : SameRow Q c d :=
  az_commute w (ap_star_add w) ab ba

theorem ah_reverse (w : rw_marked Q e o f M D P) (rb : Aligned Q e b)
    (ab : am_mul Q e o a b c) : am_mul Q e o b a c := by
  obtain ⟨d,ba,_⟩ := am_total w rb a
  exact am_move w ba am_refl am_refl (ah_comm w ba ab)

/-- Vanishing of the recovered length is equivalent to the empty row. -/
theorem ah_anisotropic (w : rw_marked Q e o f M D P) (v : ap_value Q e o x x a) :
    SameRow Q a o ↔ SameRow Q x o := by
  constructor
  · intro ao
    rcases ag_classify w x with z|⟨t,xt⟩
    · exact (am_is_zero w).mp z
    have l := ap_compat w v am_refl am_refl ao
    have h := ap_equal w (fun z => z t xt) l (ap_zero w x)
    exact (an_nonisotropic w xt fun y ry xy => ra_origin w y ((h y ry).mp xy)).elim
  intro xo
  exact ap_unique w v (ap_compat w (ap_zero w x) (am_rev xo) am_refl am_refl)

theorem ah_symmetric (w : rw_marked Q e o f M D P)
    (v : ap_value Q e o x y a) (u : ap_value Q e o y x b) : am_star Q e o a b := by
  obtain ⟨c,_,s,_⟩ := am_star_total w v.1
  exact am_star_move w s am_refl (ap_unique w (ap_swap w v s) u)

theorem ah_add_right (w : rw_marked Q e o f M D P)
    (p : ap_value Q e o t x a) (q : ap_value Q e o t y b)
    (xy : IntrinsicSum Q x y z) (ab : IntrinsicSum Q a b c) : ap_value Q e o t z c := by
  obtain ⟨i,_,ai,_⟩ := am_star_total w p.1
  obtain ⟨j,_,bj,_⟩ := am_star_total w q.1
  obtain ⟨k,ij⟩ := (an_group w).reversible.total i j
  have sum := ap_add w (ap_swap w p ai) (ap_swap w q bj) xy ij
  exact ap_swap w sum (am_star_rev w (ap_star_add w ai bj ab ij))

theorem ah_right (w : rw_marked Q e o f M D P) (p : ap_value Q e o x y a)
    (bc : am_star Q e o b c) (by' : am_mul Q e o b y z) (ac : am_mul Q e o a c t) :
    ap_value Q e o x z t := by
  obtain ⟨i,_,ai,_⟩ := am_star_total w p.1
  obtain ⟨j,bi,_⟩ := am_total w (ad_axis w by') i
  exact ap_swap w (ap_linear w (ap_swap w p ai) by' bi)
    (am_star_rev w (am_anti w ai (am_star_rev w bc) ac bi))

theorem ah_subtract (w : rw_marked Q e o f M D P)
    (ra : Aligned Q e a) (rb : Aligned Q e b) :
    ∃ c, Aligned Q e c ∧ IntrinsicSum Q c b a ∧
      ∀ d, IntrinsicSum Q d b a → SameRow Q d c := by
  have g := an_group w
  obtain ⟨c,bc⟩ := g.reversible.onto b a
  exact ⟨c,az_diff_axis w rb ra bc,an_swap w bc,fun _ db => g.cancel (an_swap w db) bc am_refl⟩

theorem ah_sum (w : rw_marked Q e o f M D P)
    (ra : Aligned Q e a) (rb : Aligned Q e b) :
    ∃ c, Aligned Q e c ∧ IntrinsicSum Q a b c ∧
      ∀ d, IntrinsicSum Q a b d → SameRow Q d c := by
  obtain ⟨c,ab⟩ := (an_group w).reversible.total a b
  exact ⟨c,an_sum_axis w ra rb ab,ab,fun _ ad => (an_group w).single ad ab⟩

#print axioms ah_comm
#print axioms ah_reverse
#print axioms ah_anisotropic
#print axioms ah_symmetric
#print axioms ah_add_right
#print axioms ah_right
#print axioms ah_subtract
#print axioms ah_sum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
