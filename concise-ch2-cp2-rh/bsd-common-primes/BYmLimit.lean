import BYmStart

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

/-- At twice the requested precision a single fitting reading suffices.
    No global bound on the original totals is assumed. -/
theorem bym_limit (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hi : rc_count Q e o i) (hm : rc_count Q e o m)
    (two : IntrinsicSum Q e e p) (pm : am_mul Q e o p m j)
    (hb : rc_count Q e o b) (late : BYmFit Q e o G i j b) :
    ∃ d, rc_count Q e o d ∧ ∀ n x, rc_count Q e o n → ¬ SameRow Q n o →
      Within Q e o d n → BOTotal Q e o G n x →
      BEBox Q e o m e n x ∧
      ∀ v t, BYmError Q e o G i n t → IntrinsicSum Q v t x → BEBox Q e o m e n v := by
  have hp := rc_succ (count_one w) two
  have np := ri_two_live w two
  have hj := count_mul w hp hm pm
  obtain ⟨k,hk,nk,all⟩ := bym_start w data hi hm two pm hb late
  obtain ⟨a,ha,pp⟩ := cd_mul w hp hp
  have na := aq_live w pp np np
  obtain ⟨g,hg,ka⟩ := cd_mul w hk ha
  obtain ⟨l,hl,control⟩ := bym_control w hi hg (aq_live w ka nk na)
  obtain ⟨d,hd,both⟩ := bb_middle_after w hb hl
  obtain ⟨c,hc,pj⟩ := cd_mul w hp hj
  have am := am_compose w pp pm pj
  obtain ⟨z,_,kc⟩ := cd_mul w hk hc
  refine ⟨d,hd,?_⟩
  intro n x hn nn dn full
  obtain ⟨bn,ln,_⟩ := both n dn
  obtain ⟨v,t,err,vt,fit⟩ := late n x hn nn bn full
  have little : ∀ y, BYmError Q e o G i n y → BEBox Q e o c e n y := by
    intro y error
    have bound := control G data n m k z y hn nn ln hm hk (am_compose w ka am kc)
      (fun i u hi ni _ => all i u hi ni) error
    exact be_reduce w hk nk hc (count_one w) hn (bym_whole w error) kc
      (am_one_right w (cd_axis w hk)) bound
  have whole := bo_signed w (bo_sum_data w data) full
  have right := little t err
  constructor
  · exact be_reduce w hp np hm (count_one w) hn whole pm (am_one_right w (cd_axis w hp))
      (be_add w hj (count_one w) (count_one w) fit
        (be_shrink w hp np hj (count_one w) hn (bym_whole w err) pj right) vt two)
  intro y u error yu
  have grp := an_group w
  obtain ⟨s,pe⟩ := grp.reversible.toProbeSum.total p e
  have wide := be_extend w hp pj (am_one_right w (cd_axis w hp)) fit
  have middle := be_add w hc hp (count_one w) wide right vt pe
  have sa := defect_assoc w pe two (ad_right w grp two am_one_left am_one_left pp)
  obtain ⟨h,uh⟩ := grp.reversible.onto u o
  have hy := whole_add w whole (whole_neg w (bym_whole w error) uh) (ro_back w yu uh)
  exact be_reduce w ha na hm (count_one w) hn hy am (am_one_right w (cd_axis w ha))
    (be_diff w hc (rc_succ hp pe) (count_one w) middle (little u error) yu sa)

#print axioms bym_limit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
