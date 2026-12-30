import RHSixAction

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

variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool} {A B C E F G U V W Z : X × X}
variable {R S : (X × X) → (X × X) → Prop} {T : X → X → Prop}

/-- Genuine divisibility in the recovered signed counts. -/
def WeightMultiple (Q : X → X → Prop) (e o s m : X) :=
  ∃ k, Whole Q e o k ∧ am_mul Q e o s k m

/-- A positive period acts trivially at all its count multiples. -/
theorem power_period (w : rw_marked Q e o f M D P)
    (fixed : rpow_at Q e o z s e) (rz : Aligned Q e z)
    (hq : rc_count Q e o q) (mul : am_mul Q e o s q p) :
    rpow_at Q e o z p e := by
  have rs := ad_axis w mul
  refine rc_induct hq (fun k => ∀ t, am_mul Q e o s k t → rpow_at Q e o z t e) ?_ ?_ p mul
  · intro k ko t sk
    exact rpow_move w (rpow_zero rz) am_refl (am_rev ((am_zero w sk).mpr (.inr ko))) am_refl
  intro k l _ ih kl t sl
  obtain ⟨u,sk,_⟩ := am_total w rs k
  exact rpow_add w (ih u sk) fixed (ag_distrib w kl sk (am_one_right w rs) sl) am_one_left

theorem six_remainder_step (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (step : IntrinsicSum Q a e b) (sum : IntrinsicSum Q r k b) :
    SameRow Q r o ∨ ∃ p, rc_count Q e o p ∧ IntrinsicSum Q p e r ∧ IntrinsicSum Q p k a := by
  rcases rc_cases hr with ro|⟨p,hp,pr⟩
  · exact .inl ro
  obtain ⟨t,pk⟩ := (an_group w).reversible.toProbeSum.total p k
  have te := (rc_add_step w pr (an_swap w pk)).mp (an_swap w sum)
  exact .inr ⟨p,hp,pr,(ag_rows w am_refl am_refl (rc_injective w te step am_refl)).mp pk⟩

theorem six_remainders (w : rw_marked Q e o f M D P)
    (h : SixCounts Q e a b c d s) (hr : rc_count Q e o r)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o) (sum : IntrinsicSum Q r k s) :
    SameRow Q r o ∨ SameRow Q r e ∨ SameRow Q r a ∨ SameRow Q r b ∨ SameRow Q r c ∨ SameRow Q r d := by
  obtain ⟨ea,ab,bc,cd,ds⟩ := h
  have oe := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  have next {x y u v : X} (xy : IntrinsicSum Q x e y) (uv : IntrinsicSum Q u e v)
      (xu : SameRow Q x u) : SameRow Q y v :=
    (an_group w).single ((ag_rows w xu am_refl am_refl).mp xy) uv
  rcases six_remainder_step w hr ds sum with ro|⟨p,hp,pr,pk⟩
  · exact .inl ro
  right
  rcases six_remainder_step w hp cd pk with po|⟨q,hq,qp,qk⟩
  · exact .inl (next pr oe po)
  right
  rcases six_remainder_step w hq bc qk with qo|⟨x,hx,xq,xk⟩
  · exact .inl (next pr ea (next qp oe qo))
  right
  rcases six_remainder_step w hx ab xk with xo|⟨y,hy,yx,yk⟩
  · exact .inl (next pr ab (next qp ea (next xq oe xo)))
  right
  rcases six_remainder_step w hy ea yk with yo|⟨z,hz,zy,zk⟩
  · exact .inl (next pr bc (next qp ab (next xq ea (next yx oe yo))))
  rcases count_partition w hz hk zk with ⟨zo,_⟩|⟨_,ko⟩
  · exact .inr (next pr cd (next qp bc (next xq ab (next yx ea (next zy oe zo)))))
  exact False.elim (nk ko)

theorem sixth_primitive (w : rw_marked Q e o f M D P)
    (pair : SixthPair Q e o u v) (h : SixCounts Q e a b c d s)
    (fixed : rpow_at Q e o u m e) : ∃ k, rc_count Q e o k ∧ am_mul Q e o s k m := by
  have neg := (an_group w).reversible.onto
  obtain ⟨n,en⟩ := neg e o
  obtain ⟨x,ux⟩ := neg u o
  obtain ⟨y,vy⟩ := neg v o
  obtain ⟨one,two,three,four,five,six,nu,ny,nn,nx,nv⟩ := sixth_cycle w pair h en ux vy
  obtain ⟨_,_,hs,ns,_⟩ := six_ranks w h
  obtain ⟨k,p,r,l,hk,sk,pr,hr,hl,rl,nl⟩ := count_remainder w (rpow_count fixed) hs ns
  have ru := ad_axis w pair.2.2
  have period := power_period w six ru hk sk
  have test {i j : X} (power : rpow_at Q e o u i j) (ri : SameRow Q r i) : SameRow Q j e :=
    rpow_unique w (rpow_add w period (rpow_move w power am_refl (am_rev ri) am_refl)
      pr am_one_left) fixed
  rcases six_remainders w h hr hl nl rl with ro|re|ra|rb|rc|rd
  · exact ⟨k,hk,am_move w sk am_refl am_refl ((rc_add_zero w ro).mp pr)⟩
  · exact False.elim (nu (test one re))
  · exact False.elim (ny (test two ra))
  · exact False.elim (nn (test three rb))
  · exact False.elim (nx (test four rc))
  exact False.elim (nv (test five rd))

#print axioms WeightMultiple
#print axioms power_period
#print axioms six_remainder_step
#print axioms six_remainders
#print axioms sixth_primitive
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
