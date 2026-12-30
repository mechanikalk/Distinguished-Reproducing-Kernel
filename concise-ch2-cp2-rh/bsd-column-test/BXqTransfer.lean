import BXqBudget
import BSpLayer
import BEColumn
import BEFiniteCompare

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f A B h g b k : X}

theorem bxq_support (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (hh : rc_count Q e o h) (hg : rc_count Q e o g)
    (support : ∀ p, CountPrime Q e o p → (CountDvd Q e o p h ↔ CountDvd Q e o p g)) :
    ∀ N, BXqBudget Q e o (BUCoeff Q e o A B h) N k →
      BXqBudget Q e o (BUCoeff Q e o A B g) N k := by
  intro N
  refine bxq_agree w (bu_data w (bu_law w hA hB hh)) (bu_data w (bu_law w hA hB hg))
    (be_finite_compare w hA hB hg support ?_)
  intro p n r hp _ left right
  obtain ⟨_,_,_,unique⟩ := bu_count w hA hB hp
  exact am_trans (am_rev (unique p n am_refl left)) (unique p r am_refl right)

/-- Remove a prime from b at each step. A prime already in the mask
    leaves the budget unchanged. Otherwise the three column terms
    each use one copy of the preceding budget. -/
theorem bxq_finite (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hh : rc_count Q e o h)
    (hb : rc_count Q e o b) (nb : ¬ SameRow Q b o) (bh : am_mul Q e o b h g)
    (hk : rc_count Q e o k) :
    ∃ l, rc_count Q e o l ∧ ∀ N, BXqBudget Q e o (BUCoeff Q e o A B h) N k →
      BXqBudget Q e o (BUCoeff Q e o A B g) N l := by
  refine row_count_descent w (fun x => ∀ y, ¬ SameRow Q x o → am_mul Q e o x h y →
    ∃ l, rc_count Q e o l ∧ ∀ N, BXqBudget Q e o (BUCoeff Q e o A B h) N k →
      BXqBudget Q e o (BUCoeff Q e o A B y) N l) ?_ hb g nb bh
  intro x hx ih y nx xy
  have hy := count_mul w hx hh xy
  rcases hs_row_cases w x e with xe|ne
  · have yh := am_congr w xy am_one_left xe am_refl
    exact ⟨k,hk,bxq_support w hA hB hh hy (fun _ _ =>
      ⟨fun hit => cd_move w hit am_refl (am_rev yh),fun hit => cd_move w hit am_refl yh⟩)⟩
  obtain ⟨p,hp,d,hd,pd⟩ := count_prime_factor w hx nx ne
  have nd := fun h₀ => nx ((am_zero w pd).mpr (.inr h₀))
  have dx := cd_drop w hd hp.1 nx (aq_comm w pd (cd_axis w hd)) hp.2.2.1
  obtain ⟨s,hs,dh⟩ := cd_mul w hd hh
  have ps := bhc_assoc w pd dh xy
  obtain ⟨l,hl,prev⟩ := ih d hd dx s nd dh
  rcases cd_decide w hp.1 hs with hit|keep
  · refine ⟨l,hl,fun N old => bxq_support w hA hB hs hy ?_ N (prev N old)⟩
    intro q hq
    refine ⟨fun qs => cd_trans w qs ⟨p,hp.1,aq_comm w ps (cd_axis w hs)⟩,?_⟩
    intro qy
    exact (count_euclid w hq hp.1 hs ps qy).elim (fun qp => cd_trans w qp hit) (fun qs => qs)
  have data := bu_data w (bu_law w hA hB hs)
  have out := bu_data w (bu_law w hA hB hy)
  obtain ⟨a,fp⟩ := data.1 p hp.1 hp.2.1
  have ha := data.2.1 p a hp.1 hp.2.1 fp
  obtain ⟨box,rel⟩ := be_column w hA hB hs hp keep ps fp
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨r,ll⟩ := plus l l
  obtain ⟨t,rl⟩ := plus r l
  exact ⟨t,count_add w (count_add w hl hl ll) hl rl,fun N old =>
    bxq_filter w data out hp.1 hp.2.1 ha box rel hl ll rl (prev N old)⟩

/-- Fix the finite exclusion and input bound before choosing N. The
    bound on the restricted totals uses precisely the same prefix. -/
theorem bxq_transfer (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (hb : rc_count Q e o b) (nb : ¬ SameRow Q b o) (hk : rc_count Q e o k) :
    ∃ l, rc_count Q e o l ∧ ∀ N, BXqBudget Q e o (BUCoeff Q e o A B h) N k →
      BXqBudget Q e o (BSpRough Q e o b (BUCoeff Q e o A B h)) N l := by
  have hh := ((bu_mask w hA hB).2 h mask).1
  obtain ⟨g,hg,bh⟩ := cd_mul w hb hh
  obtain ⟨l,hl,bound⟩ := bxq_finite w hA hB hh hb nb bh hk
  have law := bu_law w hA hB hg
  have base := bu_data w (bu_law w hA hB hh)
  refine ⟨l,hl,fun N old =>
    bxq_agree w (bu_data w law) (bsp_rough_data w base hb nb) ?_ (bound N old)⟩
  rintro n x y _ _ nx (⟨bad,yo⟩|⟨clean,ny⟩)
  · refine am_trans ?_ (am_rev yo)
    refine (hs_row_cases w x o).resolve_right ?_
    intro nz
    exact bad (fun p hp pn pb => nz (bu_omit w law hp (cd_trans w pb ⟨h,hh,bh⟩) pn nx))
  exact bu_unique w law nx (bsp_base w hh hb bh clean ny)

#print axioms bxq_support
#print axioms bxq_finite
#print axioms bxq_transfer
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
