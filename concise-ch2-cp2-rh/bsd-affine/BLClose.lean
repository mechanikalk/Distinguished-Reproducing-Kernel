import BLShift
import BLRest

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop}

/-- The weighted proper spacings approach the double total of the
    indices within every fixed fraction of the square of the endpoint.
    Both readings are constructed from the weights alone. -/
def BLClose (Q : X → X → Prop) (e o : X) (G : X → X → Prop) : Prop :=
  ∀ m, rc_count Q e o m → ¬ SameRow Q m o →
    ∃ k, rc_count Q e o k ∧
      ∀ n a b v y z, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o k n →
        BOScan Q e o (BLRest Q e o (BLWeight Q e o G) G n) o n a →
        BOTotal Q e o (BLIndex Q) n b → IntrinsicSum Q v a b →
        am_mul Q e o m v y → am_mul Q e o n n z → Box Q e o y z

/-- The difference between these two scans is the original total.
    The proper spacings miss the very row being tested. -/
theorem bl_difference (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (coeff : BOData Q e o G) (norm : G e e) (ret : BLReturn Q e o F G)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (total : BOTotal Q e o F n u)
    (rest : BOScan Q e o (BLRest Q e o (BLWeight Q e o G) G n) o n a)
    (index : BOTotal Q e o (BLIndex Q) n b) : IntrinsicSum Q u a b := by
  have mirror := bl_data w coeff
  have back := bl_unique w coeff norm data (bl_flip w data coeff ret)
  obtain ⟨s,read⟩ := (bo_sum_data w (bo_sum_data w mirror)).1 n hn nn
  have us := (bo_total_iff w data mirror).mpr back n u s hn nn total read
  have dual := bl_flip w coeff mirror (bl_reproduce w coeff norm)
  exact (ag_rows w us am_refl am_refl).mpr
    (bl_drop w mirror (bl_weight_one w) coeff dual hn nn read rest index)

theorem bl_close (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (coeff : BOData Q e o G) (norm : G e e) (ret : BLReturn Q e o F G) :
    BOThin Q e o F ↔ BLClose Q e o G := by
  constructor
  · intro thin m hm nm
    obtain ⟨k,hk,all⟩ := thin m hm nm
    refine ⟨k,hk,?_⟩
    intro n a b v y z hn nn kn rest index va mv square
    obtain ⟨u,total⟩ := (bo_sum_data w (bo_sum_data w data)).1 n hn nn
    have ua := bl_difference w data coeff norm ret hn nn total rest index
    have vu := (an_group w).cancel (an_swap w va) (an_swap w ua) am_refl
    exact all n u y z hn nn kn total (am_move w mv am_refl vu am_refl) square
  intro small m hm nm
  obtain ⟨k,hk,all⟩ := small m hm nm
  refine ⟨k,hk,?_⟩
  intro n u y z hn nn kn total mu square
  obtain ⟨a,rest⟩ := bo_exists w (bl_rest_data w (bl_data w coeff) coeff hn)
    (rc_null am_refl) hn
  obtain ⟨b,index⟩ := (bo_sum_data w (bo_sum_data w (bl_index w))).1 n hn nn
  exact all n a b u y z hn nn kn rest index
    (bl_difference w data coeff norm ret hn nn total rest index) mu square

#print axioms BLClose
#print axioms bl_difference
#print axioms bl_close
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
