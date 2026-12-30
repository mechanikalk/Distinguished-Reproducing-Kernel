import BYnLower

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

/-- The requested precision and the loss 2s² are fixed before the
    lower endpoint. The witness, when required, lies in [b,N]. -/
def BYnForce (Q : X → X → Prop) (e o : X) (F G : X → X → Prop) (i t s : X) : Prop :=
  ∀ m k v l, rc_count Q e o m → ¬ SameRow Q m o →
    am_mul Q e o s m k → am_mul Q e o s k v → IntrinsicSum Q v v l →
    ∀ b, rc_count Q e o b →
    ∃ a c, rc_count Q e o a ∧ rc_count Q e o c ∧
      ∀ n x, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o c n → BOTotal Q e o G n x →
        BEBox Q e o m e n x ∨ BYnFound Q e o F G i t a l b n

theorem byn_force (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hh : rc_count Q e o h)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (ds : IntrinsicSum Q d e s)
    (gap : BRcGap Q e o A B h d s t)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
    BYnForce Q e o (BUCoeff Q e o A B h) G i t s := by
  intro m k v l hm _ sm sk vv b hb
  have plus := (an_group w).reversible.toProbeSum.total
  have hs := rc_succ hd ds
  have ns := roc_live w hd ds
  have hk := count_mul w hs hm sm
  obtain ⟨r,hr,start⟩ := byn_start w hA hB hh hd nd ds gap path hk sk vv hb
  obtain ⟨R₀,rs⟩ := plus r s
  have hR := count_add w hr hs rs
  have nR := (ro_rise w (roc_nonnegative w hr) ⟨roc_nonnegative w hs,ns⟩ rs).2
  obtain ⟨g,hg,rg⟩ := cd_mul w hR hs
  obtain ⟨a,ha,dg⟩ := cd_mul w hd hg
  have first := start R₀ hR nR ⟨s,hs,rs⟩ a
  let stage := BYnStage Q e o (BUCoeff Q e o A B h) G i t a l b k
  have finish : ∀ u, IntrinsicSum Q r s u → stage u → stage s := by
    refine rc_induct hr (fun j => ∀ u, IntrinsicSum Q j s u → stage u → stage s) ?_ ?_
    · rintro j jo u js ⟨c,hc,old⟩
      have us := am_rev ((rc_add_zero w jo).mp (an_swap w js))
      refine ⟨c,hc,?_⟩
      intro n hn
      rcases old n hn with band|found
      · exact .inl (fun q z hq nq cq qn obs => be_more w hq
          ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr us⟩ (band q z hq nq cq qn obs))
      exact .inr found
    intro j f' hj prev jf u fs old
    obtain ⟨y,js⟩ := plus j s
    have ye := (rc_add_step w jf (an_swap w js)).mp (an_swap w fs)
    exact prev y js (byn_lower w hA hB hh hd nd ds gap path hk sk vv hb hR nR rg dg first
      (count_add w hj hs js) ⟨j,hj,an_swap w js⟩ ye old)
  obtain ⟨c,hc,last⟩ := finish R₀ rs ⟨o,rc_null am_refl,first⟩
  have data := (bo_layer w (bu_data w (bu_law w hA hB hh)) path).2
  refine ⟨a,c,ha,hc,?_⟩
  intro n x hn nn cn obs
  rcases last n hn with band|found
  · exact .inl (be_reduce w hs ns hm (count_one w) hn (bo_signed w (bo_sum_data w data) obs)
      sm (am_one_right w (cd_axis w hs)) (band n x hn nn cn (bo_inside w) obs))
  exact .inr found

#print axioms BYnForce
#print axioms byn_force
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
