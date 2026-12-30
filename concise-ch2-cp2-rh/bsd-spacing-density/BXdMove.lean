import BXdOrigin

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
variable {E₀ : X → Prop}

/-- Commute the same spacing test through the given sequence. The
    starting row H is already identified, so its continuation is forced. -/
theorem bxd_move (w : rw_marked Q e o f M D P)
    (test : BOData Q e o T) (src : BOData Q e o F) (out : BOData Q e o H)
    (eq : BOAgree Q e o (BDsPass Q e o T F) H)
    (path : BORepeat Q e o F i G) (other : BORepeat Q e o H i I) :
    BOAgree Q e o (BDsPass Q e o T G) I := by
  have walk : BOData Q e o G ∧ ∃ J, BORepeat Q e o H i J ∧
      BOAgree Q e o (BDsPass Q e o T G) J := by
    refine path (fun l V => BOData Q e o V ∧ ∃ J, BORepeat Q e o H l J ∧
      BOAgree Q e o (BDsPass Q e o T V) J)
      (fun _ zero => ⟨src,H,bo_begin zero,eq⟩) ?_
    rintro l r V ⟨data,J,seen,pair⟩ lr
    have pass := bds_data w test data
    have near := (bo_layer w out seen).2
    refine ⟨bo_repeat_data w data,BODiv Q e o J,bo_more seen lr,?_⟩
    intro n x y hn nn nx ny
    obtain ⟨u,nu⟩ := (bds_data w (bo_repeat_data w test) data).1 n hn nn
    obtain ⟨v,nv⟩ := (bo_repeat_data w pass).1 n hn nn
    have xu := bsm_move w test data n x u hn nn nx nu
    have vu := bsm_commute w test data n v u hn nn nv nu
    exact am_trans (am_trans xu (am_rev vu)) ((bo_div_iff w pass near).mpr pair n v y hn nn nv ny)
  obtain ⟨_,J,seen,agree⟩ := walk
  have both := (bo_layers w out out seen other am_refl).mpr
    (fun n _ _ hn nn => out.2.2 n n _ _ hn nn am_refl)
  intro n x y hn nn nx ny
  obtain ⟨z,nz⟩ := (bo_layer w out seen).2.1 n hn nn
  exact am_trans (agree n x z hn nn nx nz) (both n z y hn nn nz ny)

/-- At every depth and every endpoint the same signed total is obtained
    by moving the removal to immediately after the first pass. -/
theorem bxd_identify (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hp : CountPrime Q e o p) (ph : CountDvd Q e o p h)
    (other : BORepeat Q e o (BSpCut Q e o p (BODiv Q e o (BUCoeff Q e o A B h))) i I) :
    BOAgree Q e o (BDsPass Q e o (BSpRough Q e o p (BAOnes Q e)) G) I ∧
    ∀ n u v, BOTotal Q e o (BDsPass Q e o (BSpRough Q e o p (BAOnes Q e)) G) n u →
      BOTotal Q e o I n v → SameRow Q u v := by
  have src := (bu_reading w hA hB mask).1
  have cut := bsp_cut_data w (bo_repeat_data w src) hp
  have out := (bo_layer w cut other).2
  have test := bsp_rough_data w (ba_ones w) hp.1 hp.2.1
  have pass := bds_data w test (bo_layer w src path).2
  have eq := bxd_move w test src cut (bxd_origin w hA hB mask hp ph) path other
  exact ⟨eq,fun _ _ _ => bo_forward w (bo_sum_data w out) ((bo_sum_iff w pass out).mpr eq)⟩

#print axioms bxd_move
#print axioms bxd_identify
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
