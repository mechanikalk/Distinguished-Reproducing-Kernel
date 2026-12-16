import ReturnCutEvery
import ReturnCutInterior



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


variable {L A B : X → X → X → Prop} {s s' : Bool}

/-- The two exponents can be read entirely inside the open ball.
    The construction gives an actual nonzero x and an interior opposite. -/
theorem kc_ball (test : kc_trial K L e f o) :
    let Q := Links K
    ∃ x a t d z, UnitInterior Q x ∧ UnitInterior Q a ∧ x≠o ∧
      IntrinsicSum Q x a o ∧ Projective.form Q e true x x t ∧
      K x x d ∧ L a x z ∧ Times Q e f d z e ∧
      ∀ m n : Nat, (Power Q e f t m d ∧
        ∃ u, Power Q e f t n u ∧ Times Q e f u z e) ↔ (m=3 ∧ n=3) := by
  have r := datum_returns_at (kc_trial_iff.mp test).1
  obtain ⟨x,ix,nx⟩ := kc_interior r
  obtain ⟨a,xa,ia⟩ := kc_inside_neg r ix
  obtain ⟨t,d,z,tt⟩ := kc_at test nx xa
  exact ⟨x,a,t,d,z,ix,ia,nx,xa,tt⟩

/-- Restrict the competitor and the product tests to the open ball.
    No output is requested of the competitor at any exterior point. -/
theorem kc_restricted (g : kc_trial K L e f o) (B : X → X → X → Prop) :
    let Q := Links K
    (∀ x y, UnitInterior Q x → UnitInterior Q y →
      (∃ z, B x y z) ∧ ∀ z, B x y z → ∃ a d u, UnitInterior Q a ∧
        IntrinsicSum Q x a o ∧ K a y d ∧ Projective.times Q e d z u ∧
        Projective.times Q e u d d ∧ Projective.times Q e u z z) ↔
    (∀ x y, UnitInterior Q x → UnitInterior Q y → ∀ z, B x y z ↔ L x y z) := by
  intro Q
  have du := kc_trial_iff.mp g
  have r := datum_returns_at du.1
  obtain ⟨p,anc,ab,_⟩ := geometry r
  have flip := (kc_reciprocal r).mp du
  constructor
  · intro rule x y ix iy z
    obtain ⟨⟨w,bw⟩,all⟩ := rule x y ix iy
    have sub (v) (bv : B x y v) : L x y v := by
      obtain ⟨a,d,u,_,xa,cell,prod⟩ := all v bv
      exact (flip x y v).mpr ⟨a,d,xa,cell,(kc_cancel p d v).mp ⟨u,prod⟩⟩
    refine ⟨sub z,?_⟩
    intro lz
    obtain ⟨_,_,_,single⟩ := dual_value p anc ab false x y
    have eq := (single w ((sd_pair_dual du x y w).mp (sub w bw))).trans
      (single z ((sd_pair_dual du x y z).mp lz)).symm
    exact eq ▸ bw
  intro eq x y ix iy
  obtain ⟨w,lw⟩ := du.2.1 x y
  refine ⟨⟨w,(eq x y ix iy w).mpr lw⟩,?_⟩
  intro z bz
  obtain ⟨a,d,u,xa,cell,prod⟩ := g.2.2.2 x y z ((eq x y ix iy z).mp bz)
  have ia := (dc_interior_map (negate_bridge p) (fun _ _ => links_swap) xa).mp ix
  exact ⟨a,d,u,ia,xa,cell,prod⟩

#print axioms kc_ball
#print axioms kc_restricted
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
