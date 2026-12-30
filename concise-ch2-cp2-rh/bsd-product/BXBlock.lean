import BQReturn
import CountExponent

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b d j k p t x : X}

/-- A positive power of p together with the remaining count.
    No further copy of p divides the remainder. -/
def BXBlock (Q : X → X → Prop) (e o p k d a x : X) : Prop :=
  CountPrime Q e o p ∧ ¬ SameRow Q k o ∧ rpow_at Q e o p k d ∧
    rc_count Q e o a ∧ ¬ CountDvd Q e o p a ∧ am_mul Q e o d a x

/-- The cofactor contributes zero to the exponent at p. Removing
    the power therefore gives the full multiplicity and a strict drop. -/
theorem bx_block_info (w : rw_marked Q e o f M D P)
    (h : BXBlock Q e o p k d a x) :
    rc_count Q e o d ∧ ¬ SameRow Q d o ∧ ¬ SameRow Q d e ∧ rc_count Q e o x ∧
      ¬ SameRow Q x o ∧ CountDvd Q e o p d ∧ CountMultiplicity Q e o p x k ∧
      Smaller Q e o a x := by
  obtain ⟨hp,nk,pk,ha,pa,da⟩ := h
  have td := (multiplicity_power w hp pk p).1 am_refl
  obtain ⟨hd,nd⟩ := tally_input w td
  have de : ¬ SameRow Q d e := fun eq => nk (tally_unit w td eq)
  obtain ⟨i,ta⟩ := tally_exists w (hit_weight w p) ha (fun ao => pa (cd_zero w hp.1 ao))
  have io := (hs_row_cases w i o).resolve_right (fun ni => pa ((multiplicity_support w hp ta).mpr ni))
  have tx := tally_product w td ta da ((rc_add_zero w io).mpr am_refl)
  obtain ⟨hx,nx⟩ := tally_input w tx
  exact ⟨hd,nd,de,hx,nx,(multiplicity_support w hp td).mpr nk,tx,
    cd_drop w ha hd nx (aq_comm w da (cd_axis w ha)) de⟩

/-- At the greatest dividing exponent another factor in the cofactor
    would put its successor within the same exponent. -/
theorem bx_block_exists (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
    (hp : CountPrime Q e o p) (px : CountDvd Q e o p x) :
    ∃ k d a, BXBlock Q e o p k d a x := by
  obtain ⟨k,tx⟩ := tally_exists w (hit_weight w p) hx nx
  obtain ⟨⟨d,pk,a,ha,da⟩,top⟩ := multiplicity_greatest w hp tx
  refine ⟨k,d,a,hp,(multiplicity_support w hp tx).mp px,pk,ha,?_,da⟩
  rintro ⟨u,hu,pu⟩
  obtain ⟨l,kl⟩ := (an_group w).reversible.toProbeSum.total k e
  obtain ⟨v,dp,_⟩ := am_total w (ad_axis w da) p
  have pl := rpow_succ pk kl (aq_comm w dp (cd_axis w hp.1))
  exact read_no_back w ⟨e,count_one w,am_one_live w,kl⟩
    (top l v pl ⟨u,hu,am_compose w dp pu da⟩)

theorem bx_block_same (w : rw_marked Q e o f M D P)
    (l : BXBlock Q e o p k d a x) (r : BXBlock Q e o p j b t x) :
    SameRow Q k j ∧ SameRow Q d b ∧ SameRow Q a t := by
  obtain ⟨_,nd,_,_,_,_,tk,_⟩ := bx_block_info w l
  obtain ⟨_,_,_,_,_,_,tj,_⟩ := bx_block_info w r
  obtain ⟨_,_,pk,_,_,da⟩ := l
  obtain ⟨_,_,pj,_,_,bt⟩ := r
  have kj := tally_unique w (hit_weight w p) tk tj
  have db := rpow_congr w pk pj am_refl kj
  exact ⟨kj,db,(am_cancel w nd da (am_move w bt (am_rev db) am_refl am_refl)).mpr am_refl⟩

#print axioms BXBlock
#print axioms bx_block_info
#print axioms bx_block_exists
#print axioms bx_block_same
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
