import BSpRough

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
variable {F G H : X → X → Prop}

theorem bsp_agree (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (out : BOData Q e o G)
    (agree : BOAgree Q e o F G) (fade : BOFades Q e o F j) :
    BOFades Q e o G j := by
  obtain ⟨U,path,thin⟩ := fade
  obtain ⟨V,back⟩ := bo_supply (F:=G) (bo_layer w data path).1
  exact ⟨V,back,(bo_replace w data out agree back am_refl).mp ⟨U,path,thin⟩⟩

/-- At a multiple of p the mask gives the same decision on the
    quotient. A missed multiple has a blank spaced entry already. -/
theorem bsp_lift_diff (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (miss : ¬ CountDvd Q e o p t)
    (rel : BSpDiff Q e o p F G) :
    BSpDiff Q e o p (BSpRough Q e o t F) (BSpRough Q e o t G) := by
  rintro n x y z hn nn (⟨bad,xo⟩|⟨keep,fx⟩) shifted read
  · have zo := (read.resolve_right (fun h => bad h.1)).2
    have yo : SameRow Q y o := by
      rcases shifted with ⟨d,hd,pd,dy⟩|⟨_,yo⟩
      · exact (dy.resolve_right (fun h => bad ((bsp_avoid_mul w hp hd pd miss).mpr h.1))).2
      exact yo
    exact (rc_add_zero w yo).mpr (am_trans zo (am_rev xo))
  have gz := (read.resolve_left (fun h => h.1 keep)).2
  refine rel n x y z hn nn fx ?_ gz
  rcases shifted with ⟨d,hd,pd,dy⟩|skipped
  · have ok := (bsp_avoid_mul w hp hd pd miss).mp keep
    exact .inl ⟨d,hd,pd,(dy.resolve_left (fun h => h.1 ok)).2⟩
  exact .inr skipped

/-- Move one divisor pass across every finite mask. A repeated prime
    makes no change. A new prime contributes one spaced difference
    after the remaining mask has passed through the divisor sum. -/
theorem bsp_lift (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hyp : ∀ u, rc_count Q e o u → ¬ SameRow Q u o →
      BOFades Q e o (BODiv Q e o (BSpRough Q e o u F)) j) :
    BOFades Q e o (BSpRough Q e o t (BODiv Q e o F)) j := by
  refine row_count_descent w (fun x => ∀ G, BOData Q e o G → ¬ SameRow Q x o →
    (∀ u, rc_count Q e o u → ¬ SameRow Q u o →
      BOFades Q e o (BODiv Q e o (BSpRough Q e o u G)) j) →
    BOFades Q e o (BSpRough Q e o x (BODiv Q e o G)) j) ?_ ht F data nt hyp
  intro x hx ih G src nx all
  have div := bo_repeat_data w src
  have goal := bsp_rough_data w div hx nx
  rcases hs_row_cases w x e with xe|ne
  · have base := bsp_rough_data w src (count_one w) (am_one_live w)
    have fade := bsp_agree w (bo_repeat_data w base) div
      ((bo_div_iff w base src).mpr (bsp_rough_unit w src)) (all e (count_one w) (am_one_live w))
    refine bsp_agree w div goal ?_ fade
    intro n a b hn nn left right
    have ok : BSpAvoid Q e o x n := fun p hp pn px =>
      bsp_avoid_unit w n p hp pn (cd_move w px am_refl xe)
    exact div.2.2 n n a b hn nn am_refl left (right.resolve_left (fun hit => hit.1 ok)).2
  obtain ⟨p,hp,s,hs,ps⟩ := count_prime_factor w hx nx ne
  have ns := fun so => nx ((am_zero w ps).mpr (.inr so))
  have sx := cd_drop w hs hp.1 nx (aq_comm w ps (cd_axis w hs)) hp.2.2.1
  rcases cd_decide w hp.1 hs with hit|miss
  · refine bsp_agree w (bsp_rough_data w div hs ns) goal ?_ (ih s hs sx G src ns all)
    intro n a b hn nn left right
    exact am_rev (bsp_rough_dup w div hp hs ps hit n b a hn nn right left)
  have cut := bsp_cut_data w src hp
  have short : BOFades Q e o (BSpRough Q e o s (BODiv Q e o (BSpCut Q e o p G))) j := by
    refine ih s hs sx _ cut ns ?_
    intro u hu nu
    obtain ⟨v,hv,pu⟩ := cd_mul w hp.1 hu
    have nv := aq_live w pu hp.2.1 nu
    have before := bsp_rough_data w src hv nv
    have after := bsp_rough_data w cut hu nu
    exact bsp_agree w (bo_repeat_data w before) (bo_repeat_data w after)
      ((bo_div_iff w before after).mpr (bsp_rough_more w src hp hu pu)) (all v hv nv)
  have first := bsp_rough_data w (bo_repeat_data w cut) hs ns
  have last := bsp_rough_data w (bsp_cut_data w div hp) hs ns
  have fade := bsp_diff_fades w first last hp (bsp_lift_diff w hp miss (bsp_cut_div w src hp)) short
  refine bsp_agree w last goal ?_ fade
  intro n a b hn nn left right
  exact am_rev (bsp_rough_more w div hp hs ps n b a hn nn right left)

#print axioms bsp_agree
#print axioms bsp_lift_diff
#print axioms bsp_lift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
