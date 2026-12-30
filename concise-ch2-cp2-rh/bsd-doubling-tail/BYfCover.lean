import BYfWeight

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

/-- Every sufficiently late endpoint admits a weight at least c.
    Advance one position at a time, doubling p only on reaching 2p. -/
theorem byf_cover (w : rw_marked Q e o f M D P) (hc : rc_count Q e o c) :
    ∃ b, rc_count Q e o b ∧ ∀ i, Within Q e o b i →
      ∃ y, BYfWeight Q e o i y ∧ rc_count Q e o y ∧ ¬ SameRow Q y o ∧ Within Q e o c y := by
  have plus := (an_group w).reversible.toProbeSum.total
  have he := count_one w
  obtain ⟨d,two⟩ := plus e e
  have hd := rc_succ he two
  obtain ⟨b,cb,hb⟩ := bmo_pow w hd hc
  refine ⟨b,hb,?_⟩
  rintro i ⟨a,ha,ba⟩
  have find : ∀ i, IntrinsicSum Q b a i → ∃ j p t, rpow_at Q e o d j p ∧
      Within Q e o c j ∧ Within Q e o p i ∧ IntrinsicSum Q p p t ∧ Within Q e o i t := by
    refine rc_induct ha (fun a => ∀ i, IntrinsicSum Q b a i → ∃ j p t, rpow_at Q e o d j p ∧
      Within Q e o c j ∧ Within Q e o p i ∧ IntrinsicSum Q p p t ∧ Within Q e o i t) ?_ ?_
    · intro a ao i bi
      obtain ⟨t,bb⟩ := plus b b
      have eq := (rc_add_zero w ao).mp bi
      exact ⟨c,b,t,cb,bo_inside w,⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr eq⟩,bb,b,hb,(ag_rows w eq am_refl am_refl).mp bb⟩
    intro a a' ha ih aa i' bi'
    obtain ⟨i,bi⟩ := plus b a
    have ii := (rc_add_step w aa bi).mp bi'
    obtain ⟨j,p,t,pow,cj,pi,pp,it⟩ := ih i bi
    have hp := bmo_count w hd pow
    have ht := count_add w hp hp pp
    rcases rc_distance w (rc_succ (count_add w hb ha bi) ii) ht with ⟨v,hv,iv|tv⟩
    · exact ⟨j,p,t,pow,cj,within_trans w pi ⟨e,he,ii⟩,pp,v,hv,iv⟩
    obtain ⟨j',jj⟩ := plus j e
    obtain ⟨s,tt⟩ := plus t t
    have jt := rpow_succ pow jj ((ri_double w two).mpr pp)
    exact ⟨j',t,s,jt,within_trans w cj ⟨e,he,jj⟩,⟨v,hv,tv⟩,tt,
      bds_harmonic_add w it (be_pos w ht (bmo_live w (ri_two_live w two) jt)) ii tt⟩
  obtain ⟨j,p,t,pow,cj,pi,pp,it⟩ := find i ba
  obtain ⟨l,jl⟩ := plus j d
  obtain ⟨u,lu⟩ := plus l e
  obtain ⟨q,iq⟩ := plus i e
  have hl := count_add w (rpow_count pow) hd jl
  have hu := rc_succ hl lu
  obtain ⟨y,hy,ul⟩ := cd_mul w hu hl
  have ly := be_mono w hl (be_pos w hu (roc_live w hl lu)) (am_one_right w (cd_axis w hl))
    (aq_comm w ul (cd_axis w hl))
  have cy := within_trans w (within_trans w cj ⟨d,hd,jl⟩) ly
  have dy := within_trans w ⟨j,rpow_count pow,an_swap w jl⟩ ly
  refine ⟨y,⟨d,j,p,l,u,t,q,two,pow,jl,lu,ul,pp,it,iq,within_trans w pi ⟨e,he,iq⟩⟩,hy,?_,cy⟩
  intro yo
  obtain ⟨v,hv,dv⟩ := dy
  exact ri_two_live w two (ro_proper w (roc_nonnegative w hd) (roc_nonnegative w hv)
    ((ag_rows w am_refl am_refl yo).mp dv)).1

#print axioms byf_cover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
