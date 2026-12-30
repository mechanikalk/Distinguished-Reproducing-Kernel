import BSlReverse

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P F G : X → X → Prop}
variable {e o f p t j : X}

/-- Follow the observed difference through its actual divisor passes.
    The paired path supplies the input to the final inversion. -/
theorem bsl_diff_fades (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (out : BOData Q e o G) (hp : CountPrime Q e o p)
    (rel : BSpDiff Q e o p F G) (fade : BOFades Q e o G j) : BOFades Q e o F j := by
  obtain ⟨V,path,thin⟩ := fade
  have pair : BOData Q e o V ∧ ∃ U, BORepeat Q e o F j U ∧ BSpDiff Q e o p U V := by
    refine path (fun i S => BOData Q e o S ∧ ∃ R,
      BORepeat Q e o F i R ∧ BSpDiff Q e o p R S) (fun _ io => ⟨out,F,bo_begin io,rel⟩) ?_
    rintro _ _ S ⟨dst,R,prev,old⟩ step
    exact ⟨bo_repeat_data w dst,_,bo_more prev step,
      bsp_diff_pass w (bo_layer w data prev).2 dst hp old⟩
  obtain ⟨dst,U,back,diff⟩ := pair
  exact ⟨U,back,bsl_reverse w (bo_layer w data back).2 dst hp diff thin⟩

/-- Moving a fixed cut through one divisor pass preserves the growth
    decision. A prime already in the smaller cut contributes no difference. -/
theorem bsl_lift (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) :
    BOFades Q e o (BSpRough Q e o t (BODiv Q e o F)) j ↔
      BOFades Q e o (BODiv Q e o (BSpRough Q e o t F)) j := by
  refine row_count_descent w (fun x => ∀ H, BOData Q e o H → ¬ SameRow Q x o →
    (BOFades Q e o (BSpRough Q e o x (BODiv Q e o H)) j ↔
      BOFades Q e o (BODiv Q e o (BSpRough Q e o x H)) j)) ?_ ht F data nt
  intro x hx ih H src nx
  have div := bo_repeat_data w src
  have left := bsp_rough_data w div hx nx
  have right := bsp_rough_data w src hx nx
  rcases hs_row_cases w x e with xe|ne
  · have unit (K : X → X → Prop) (law : BOData Q e o K) :
        BOAgree Q e o (BSpRough Q e o x K) K := by
      intro n a b hn nn l r
      have ok : BSpAvoid Q e o x n := fun p hp pn px =>
        bsp_avoid_unit w n p hp pn (cd_move w px am_refl xe)
      exact law.2.2 n n a b hn nn am_refl (l.resolve_left (fun h => h.1 ok)).2 r
    exact (be_finite_fades w left div (unit _ div) j).trans
      (be_finite_fades w (bo_repeat_data w right) div
        ((bo_div_iff w right src).mpr (unit _ src)) j).symm
  obtain ⟨p,hp,s,hs,ps⟩ := count_prime_factor w hx nx ne
  have ns := fun so => nx ((am_zero w ps).mpr (.inr so))
  have sx := cd_drop w hs hp.1 nx (aq_comm w ps (cd_axis w hs)) hp.2.2.1
  rcases cd_decide w hp.1 hs with hit|miss
  · have a := bsp_rough_data w div hs ns
    have b := bsp_rough_data w src hs ns
    exact (be_finite_fades w left a (bsp_rough_dup w div hp hs ps hit) j).trans
      ((ih s hs sx H src ns).trans (be_finite_fades w (bo_repeat_data w right)
        (bo_repeat_data w b) ((bo_div_iff w right b).mpr (bsp_rough_dup w src hp hs ps hit)) j).symm)
  have cut := bsp_cut_data w src hp
  have a := bsp_rough_data w (bsp_cut_data w div hp) hs ns
  have b := bsp_rough_data w cut hs ns
  have c := bsp_rough_data w (bo_repeat_data w cut) hs ns
  have diff := bsp_lift_diff w hp miss (bsp_cut_div w src hp)
  refine (be_finite_fades w left a (bsp_rough_more w div hp hs ps) j).trans ?_
  refine Iff.trans ⟨bsl_diff_fades w c a hp diff, bsp_diff_fades w c a hp diff⟩ ?_
  exact (ih s hs sx _ cut ns).trans (be_finite_fades w (bo_repeat_data w right)
    (bo_repeat_data w b) ((bo_div_iff w right b).mpr (bsp_rough_more w src hp hs ps)) j).symm

#print axioms bsl_diff_fades
#print axioms bsl_lift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
