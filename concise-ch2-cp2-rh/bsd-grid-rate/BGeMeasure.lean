import BGeRows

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
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- The same thin residual accounts for the cleared difference of
    the original double total and the unit total at every endpoint. -/
theorem bge_measure (w : rw_marked Q e o f M D P)
    (data : BOData Q e o V) (ha : rc_count Q e o a) (hb : rc_count Q e o b)
    (rate : BGeRate Q e o a b V) :
    ∃ R, BOData Q e o R ∧ BOThin Q e o R ∧
      ∀ n x y z u v, BOTotal Q e o V n x → BOTotal Q e o (BAOnes Q e) n y →
        BOTotal Q e o R n z → am_mul Q e o b x u → am_mul Q e o a y v →
        IntrinsicSum Q z v u := by
  obtain ⟨R,src,thin,residual⟩ := rate
  obtain ⟨F,left,scale⟩ := bge_mul w data (show Whole Q e o b from .inl hb)
  obtain ⟨G,right,mult⟩ := bge_mul w (ba_ones w) (show Whole Q e o a from .inl ha)
  have add : BGeAdd Q e o R G F := by
    intro n z v u hn nn nz nv nu
    obtain ⟨x,nx⟩ := data.1 n hn nn
    have av := am_congr w (am_one_right w (cd_axis w ha))
      (mult n e v hn nn am_refl nv) am_refl am_refl
    exact (ag_rows w am_refl av am_refl).mp
      (residual n x z u hn nn nx nz (scale n x u hn nn nx nu))
  refine ⟨R,src,thin,?_⟩
  intro n x y z u v tx ty tz bx ay
  have hn := tx (fun i _ => rc_count Q e o i) (fun _ _ io _ => rc_null io)
    (fun _ _ _ _ hi _ ij _ => rc_succ hi ij)
  obtain ⟨r,tr⟩ := bo_exists w (bo_sum_data w left) (rc_null am_refl) hn
  obtain ⟨s,ts⟩ := bo_exists w (bo_sum_data w right) (rc_null am_refl) hn
  have ru := am_congr w (bsl_total w left (cd_axis w hb) scale tx tr) bx am_refl am_refl
  have sv := am_congr w (bsl_total w right (cd_axis w ha) mult ty ts) ay am_refl am_refl
  exact (ag_rows w am_refl sv ru).mp ((bfs_totals w src right left add).1 n z s r tz ts tr)

#print axioms bge_measure
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
