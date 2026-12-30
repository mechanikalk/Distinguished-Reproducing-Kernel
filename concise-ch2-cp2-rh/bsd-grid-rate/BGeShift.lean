import BGeWalk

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

theorem bge_shift (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (path : BORepeat Q e o F i G)
    (hp : CountPrime Q e o p) (hd : rc_count Q e o d) (de : IntrinsicSum Q d e p)
    (ok : BFsTest Q e o C) (stable : BFsStable Q e o p C) :
    ∃ W, BORepeat Q e o (BSpCut Q e o p F) i W ∧
      BGeChange Q e o p d i C (BSpCut Q e o p G) W := by
  have all : BOData Q e o G ∧ ∀ r V, BORepeat Q e o (BSpCut Q e o p G) r V →
      ∀ k, IntrinsicSum Q i r k →
        ∃ W, BORepeat Q e o (BSpCut Q e o p F) k W ∧ BGeChange Q e o p d i C V W := by
    refine path (fun i G => BOData Q e o G ∧ ∀ r V, BORepeat Q e o (BSpCut Q e o p G) r V →
      ∀ k, IntrinsicSum Q i r k →
        ∃ W, BORepeat Q e o (BSpCut Q e o p F) k W ∧ BGeChange Q e o p d i C V W) ?_ ?_
    · intro j jo
      refine ⟨src,?_⟩
      intro r V later k jr
      refine ⟨V,bsp_join w (bo_begin jo) later jr,?_⟩
      intro a b ha hb rate
      exact ⟨e,e,a,b,rpow_move w (rpow_zero (cd_axis w hp.1)) am_refl (am_rev jo) am_refl,
        rpow_move w (rpow_zero (cd_axis w hd)) am_refl (am_rev jo) am_refl,
        am_one_right w (cd_axis w ha),am_one_right w (cd_axis w hb),rate⟩
    rintro j l U ⟨data,ih⟩ jl
    refine ⟨bo_repeat_data w data,?_⟩
    intro r V later k lr
    have fromCut := bo_repeat_data w (bsp_cut_data w data hp)
    have toCut := bsp_cut_data w (bo_repeat_data w data) hp
    obtain ⟨Y,prior,diff⟩ := bge_walk w fromCut toCut hp (bsp_cut_div w data hp) later
    obtain ⟨s,er⟩ := (an_group w).reversible.toProbeSum.total e r
    have oe := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
    have js := an_swap w (defect_assoc w (an_swap w er) (an_swap w jl) (an_swap w lr))
    obtain ⟨W,full,prev⟩ := ih s Y (bsp_join w (bo_more (bo_begin am_refl) oe) prior er) k js
    exact ⟨W,full,bge_change w (bo_layer w fromCut prior).2 (bo_layer w toCut later).2
      hp hd de ok stable diff jl prev⟩
  exact all.2 o _ (bo_begin am_refl) i ((rc_add_zero w am_refl).mpr am_refl)

/-- Row names and the presentation of the restriction do not change
    the rate at the next divisor pass. -/
theorem bge_agree (w : rw_marked Q e o f M D P)
    (dg : BOData Q e o G)
    (eq : BOAgree Q e o F G) (rate : BGeRate Q e o a b (BODiv Q e o G)) :
    BGeRate Q e o a b (BODiv Q e o F) := by
  obtain ⟨R,dr,tr,res⟩ := rate
  refine ⟨R,dr,tr,?_⟩
  intro n x y z hn nn nx ny bx
  obtain ⟨t,nt⟩ := (bo_repeat_data w dg).1 n hn nn
  have xt := bo_forward w dg eq nx nt
  exact res n t y z hn nn nt ny (am_move w bx am_refl xt am_refl)

#print axioms bge_shift
#print axioms bge_agree
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
