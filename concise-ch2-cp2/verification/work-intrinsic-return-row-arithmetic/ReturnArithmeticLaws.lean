import ReturnArithmeticField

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
/-- These are the laws for relations on names. Every equality of
    outputs is tested on the whole contact row. -/
theorem ah_arithmetic (h : Concise.ContactInput.rows Q) :
    ∃ e o f M D P, rw_marked Q e o f M D P ∧
      ag_laws Q o ∧ ¬ SameRow Q e o ∧ ¬ IntrinsicSum Q e e o ∧
      (SumLaws Q o ↔ ∀ x, Origin Q x → x=o) ∧
      (∀ a b, Aligned Q e a → Aligned Q e b →
        (∃ c, Aligned Q e c ∧ IntrinsicSum Q a b c ∧
          ∀ d, IntrinsicSum Q a b d → SameRow Q d c) ∧
        (∃ c, Aligned Q e c ∧ IntrinsicSum Q c b a ∧
          ∀ d, IntrinsicSum Q d b a → SameRow Q d c) ∧
        ∃ c, Aligned Q e c ∧ am_mul Q e o a b c ∧ am_mul Q e o b a c ∧
          (SameRow Q c o ↔ SameRow Q a o ∨ SameRow Q b o) ∧
          ∀ d, am_mul Q e o a b d → SameRow Q d c) ∧
      (∀ a, Aligned Q e a →
        am_mul Q e o e a a ∧ am_mul Q e o a e a ∧
        am_mul Q e o o a o ∧ am_mul Q e o a o o ∧
        (∃ b, Aligned Q e b ∧ am_star Q e o a b ∧ am_star Q e o b a ∧
          ∀ c, am_star Q e o a c → SameRow Q c b) ∧
        (¬ SameRow Q a o → ∃ b, Aligned Q e b ∧ ¬ SameRow Q b o ∧ ls_inverse Q e a b ∧
          am_mul Q e o a b e ∧ am_mul Q e o b a e ∧
          (∀ z, am_mul Q e o a z e → SameRow Q z b) ∧
          ∀ z, am_mul Q e o z a e → SameRow Q z b)) ∧
      (∀ a b c x y u v, am_mul Q e o a b c → am_mul Q e o b x y →
        am_mul Q e o c x u → am_mul Q e o a y v → SameRow Q u v) ∧
      (∀ a x y z u v t, IntrinsicSum Q x y z → am_mul Q e o a x u →
        am_mul Q e o a y v → am_mul Q e o a z t → IntrinsicSum Q u v t) ∧
      (∀ a b c x u v t, IntrinsicSum Q a b c → am_mul Q e o a x u →
        am_mul Q e o b x v → am_mul Q e o c x t → IntrinsicSum Q u v t) ∧
      (∀ a b c x y z, am_star Q e o a x → am_star Q e o b y →
        IntrinsicSum Q a b c → IntrinsicSum Q x y z → am_star Q e o c z) ∧
      (∀ a b c x y z, am_star Q e o a x → am_star Q e o b y →
        am_mul Q e o a b c → am_mul Q e o y x z → am_star Q e o c z) ∧
      ∃ i j, am_star Q e o i j ∧ ¬ SameRow Q i j := by
  obtain ⟨e,o,f,M,D,P,w⟩ := rw_literal.mp h
  have g := an_group w
  refine ⟨e,o,f,M,D,P,w,g,am_one_live w,an_not_two w,ag_named w g,?_,?_,
    fun _ _ _ _ _ _ _ => am_assoc w,
    fun _ _ _ _ _ _ _ => ag_distrib w,
    fun _ _ _ _ _ _ _ => ad_right w g,
    fun _ _ _ _ _ _ => ap_star_add w,
    fun _ _ _ _ _ _ => am_anti w,am_skew_witness w⟩
  · intro a b ra rb
    obtain ⟨c,m,s⟩ := am_total w ra b
    exact ⟨ah_sum w ra rb,ah_subtract w ra rb,c,am_closed w m rb,m,
      ah_reverse w rb m,am_zero w m,s⟩
  intro a ra
  exact ⟨am_one_left,am_one_right w ra,am_zero_left,am_zero_right w ra,
    am_star_total w ra,am_inverse w ra⟩

#print axioms ah_arithmetic
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
