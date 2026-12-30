import BYfRun
import BYfSquare
import BYfTail
import BYfHead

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
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

variable {E₀ : Prop}

/-- A single pass upgrades a fixed lower bound at each requested
    scale to a bound on every later square, in the same sign. -/
theorem byf_push (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hz : Whole Q e o z) (run : BYfRun Q e o F z E₀) :
    BYfRise Q e o (BODiv Q e o F) z E₀ := by
  intro k hk
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨j,zj⟩ := grp.reversible.onto z o
  have hj := whole_neg w hz zj
  rcases byf_early w data hj zj run with done|⟨c,hc,early⟩
  · exact .inl done
  obtain ⟨p,kc⟩ := plus k c
  have hp := count_add w hk hc kc
  obtain ⟨δ,two⟩ := plus e e
  have hd := rc_succ (count_one w) two
  obtain ⟨φ,hf,four⟩ := cd_mul w hd hd
  obtain ⟨σ,hs,sq⟩ := cd_mul w hf hf
  obtain ⟨l,hl,ps⟩ := cd_mul w hp hs
  obtain ⟨m,ll⟩ := plus l l
  rcases run m (count_add w hl hl ll) with done|⟨a,b,g,ha,na,aa,mb,low⟩
  · exact .inl done
  obtain ⟨h,hh,lb⟩ := cd_mul w hl (count_mul w ha ha aa)
  have double := ad_right w grp ll lb lb mb
  obtain ⟨d,hD,da⟩ := cd_mul w hd ha
  refine .inr ⟨d,hD,aq_live w da (ri_two_live w two) na,?_⟩
  intro n u y s t hn dn total zu nn kt
  have hs' := count_mul w hn hn nn
  obtain ⟨r,_,cs⟩ := cd_mul w hc hs'
  obtain ⟨v,_,pt⟩ := cd_mul w hp hs'
  obtain ⟨x,q,i,f',hx,xn,dx,qn,xx,hi,vf⟩ := byf_square w two four sq hp ps ha na aa lb da hn dn nn pt
  have src := bk_at_data w data hn
  obtain ⟨A,left⟩ := bo_exists w src (rc_null am_refl) hx
  obtain ⟨B,right⟩ := bo_exists w src (rc_null am_refl) hn
  obtain ⟨Y',zA,_⟩ := am_total w (ad_axis w zu) A
  have zB := am_move w zu am_refl (bk_transfer w data hn total right) am_refl
  rcases byf_head w data ha na ((ri_double w two).mp da) hh double hn low dx qn left zA xx hi with done|fy
  · exact .inl done
  obtain ⟨g',yr⟩ := plus y r
  rcases byf_tail w data hc hj zj hn hx xn (early n) left right zA zB nn cs yr with done|yg
  · exact .inl done
  exact .inr (byf_peel w (an_swap w (ad_right w grp kc kt cs pt)) (an_swap w yr)
    (within_trans w vf (within_trans w fy yg)))

#print axioms byf_push
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
