import BYzSum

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
variable {L : X}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- The new constant row under the simultaneous square and cube
    scaling of the two grid coordinates. -/
def BYzPower (Q : X → X → Prop) (e o B p u c : X) : Prop :=
  ∃ v t d, hs_cube Q e o u v ∧ am_mul Q e o v v t ∧ am_mul Q e o B t d ∧
    BVAt Q e o p d c

theorem byz_power (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hB : Whole Q e o B) : BCvRange Q e o p (BYzPower Q e o B p) := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    obtain ⟨v,cube,_⟩ := denominator_cube w (cd_axis w hx)
    have hv := bp_whole_cube w (.inl hx) cube
    obtain ⟨t,vv,_⟩ := am_total w (am_star_axis w (whole_real w hv)) v
    obtain ⟨d,bt,_⟩ := am_total w (am_star_axis w (whole_real w hB)) t
    have hd := whole_mul w hB (.inl (whole_square w hv vv)) bt
    obtain ⟨c,hc,cp,dc⟩ := bv_reduce w hp (count_one w)
      (fun hit => bsp_avoid_unit w e p hp hit hit) hd am_one_left
    exact ⟨c,hc,cp,v,t,d,cube,vv,bt,dc⟩
  · rintro x c r hc hr cp rp ⟨_,_,_,⟨_,xx,xq⟩,vv,bt,dc⟩ ⟨_,_,_,⟨_,xx',xq'⟩,vv',bt',dr⟩
    have eq := am_congr w xq xq' am_refl (am_congr w xx xx' am_refl am_refl)
    have same := am_congr w bt bt' am_refl (am_congr w vv vv' eq eq)
    exact bv_unique w hp hc hr cp rp (bv_at_move w dc same am_refl) dr
  rintro x y c r ⟨v,t,d,⟨q,xx,xq⟩,vv,bt,dc⟩ xy cr
  exact ⟨v,t,d,⟨q,am_move w xx xy xy am_refl,am_move w xq xy am_refl am_refl⟩,
    vv,bt,bv_at_move w dc am_refl cr⟩

/-- A cube label can be a whole row, including a negative row. -/
def BYzSixBlock (Q : X → X → Prop) (e o p t i : X) : Prop :=
  ∃ x r, rc_count Q e o x ∧ IntrinsicSum Q x e i ∧ hs_cube Q e o x r ∧ BVAt Q e o p r t

theorem byz_six_decide (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (ht : Whole Q e o t) (hi : rc_count Q e o i) :
    BYzSixBlock Q e o p t i ∨ ¬ BYzSixBlock Q e o p t i := by
  rcases rc_cases hi with io|⟨x,hx,xi⟩
  · exact .inr (fun ⟨_,_,hu,ui,_⟩ => roc_live w hu ui io)
  obtain ⟨r,cube,_⟩ := denominator_cube w (cd_axis w hx)
  obtain ⟨z,tz⟩ := (an_group w).reversible.onto t r
  have hz := bpo_diff w (bp_whole_cube w (.inl hx) cube) ht (an_swap w tz)
  rcases bcv_decide w hp hz with yes|no
  · exact .inl ⟨x,r,hx,xi,cube,z,tz,yes⟩
  refine .inr ?_
  rintro ⟨y,s,_,yi,⟨_,yy,yl⟩,st⟩
  obtain ⟨_,xx,xk⟩ := cube
  have yx := rc_injective w yi xi am_refl
  have sr := am_congr w yl xk yx (am_congr w yy xx yx yx)
  have tt : BVAt Q e o p t t := bv_equal w hp am_refl
  exact no (bv_blank w (bv_diff w hp tt (bv_at_move w st sr am_refl) tz
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) t).2))

#print axioms BYzPower
#print axioms byz_power
#print axioms BYzSixBlock
#print axioms byz_six_decide

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
