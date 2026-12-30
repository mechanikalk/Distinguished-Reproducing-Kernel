import BKrAcross
import BQBoxDiff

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
variable {E₀ : X → Prop}

variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- Test the two original columns against the very same remainder.
    The bound is fixed before asking for arbitrarily late endpoints.
    The remainder is allowed to vary even with the endpoint. -/
def BKrTogether (Q : X → X → Prop) (e o : X) (G H : X → X → Prop) (t : X) : Prop :=
  ∃ m, rc_count Q e o m ∧ ∀ b, rc_count Q e o b →
    ∃ n x y r u v a c, rc_count Q e o n ∧ ¬ SameRow Q n o ∧ Within Q e o b n ∧
      BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t G))) n x ∧
      BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t H))) n y ∧
      IntrinsicSum Q x r a ∧ IntrinsicSum Q y r c ∧
      am_mul Q e o n n u ∧ am_mul Q e o m u v ∧ Box Q e o a v ∧ Box Q e o c v

theorem bkr_swap (both : BKrTogether Q e o G H t) : BKrTogether Q e o H G t := by
  obtain ⟨m,hm,late⟩ := both
  refine ⟨m,hm,?_⟩
  intro b hb
  obtain ⟨n,x,y,r,u,v,a,c,hn,nn,bn,first,last,xr,yr,sq,mu,ba,bc⟩ := late b hb
  exact ⟨n,y,x,r,u,v,c,a,hn,nn,bn,last,first,yr,xr,sq,mu,bc,ba⟩

theorem bkr_agree (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (out : BOData Q e o H) (same : BOAgree Q e o G H)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) :
    BOAgree Q e o (BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t G)))) (BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t H)))) := by
  have left := bnp_only w (bsp_rough_data w data ht nt)
  have right := bnp_only w (bsp_rough_data w out ht nt)
  refine (bo_total_iff w (bo_repeat_data w left) (bo_repeat_data w right)).mpr
    ((bo_div_iff w left right).mpr ?_)
  intro m x y hm nm first last
  have zero : ¬ BNpPower Q e o m ∨ ¬ BSpAvoid Q e o t m → SameRow Q x y :=
    fun miss => am_trans (bcd_unused miss first) (am_rev (bcd_unused miss last))
  rcases first with ⟨power,⟨no,_⟩|⟨keep,old⟩⟩|⟨no,_⟩
  · exact zero (.inr no)
  · exact same m x y hm nm old
      ((last.resolve_right (fun h => h.1 power)).2.resolve_left (fun h => h.1 keep)).2
  exact zero (.inl no)

theorem bkr_identical (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (out : BOData Q e o H) (same : BOAgree Q e o G H)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) : BKrTogether Q e o G H t := by
  have ho : rc_count Q e o o := rc_null am_refl
  refine ⟨o,ho,?_⟩
  intro b hb
  obtain ⟨n,bn⟩ := (an_group w).reversible.toProbeSum.total b e
  have hn := rc_succ hb bn
  have nn := roc_live w hb bn
  have left := bnp_only w (bsp_rough_data w data ht nt)
  have right := bnp_only w (bsp_rough_data w out ht nt)
  obtain ⟨x,first⟩ := bo_exists w (bo_sum_data w (bo_repeat_data w left)) ho hn
  obtain ⟨y,last⟩ := bo_exists w (bo_sum_data w (bo_repeat_data w right)) ho hn
  have xy := bkr_agree w data out same ht nt n x y hn nn first last
  obtain ⟨r,xr⟩ := (an_group w).reversible.onto x o
  obtain ⟨u,_,nu⟩ := cd_mul w hn hn
  exact ⟨n,x,y,r,u,o,o,o,hn,nn,⟨e,count_one w,bn⟩,first,last,xr,
    (ag_rows w xy am_refl am_refl).mp xr,nu,am_zero_left,be_self w ho,be_self w ho⟩

/-- One larger layer cannot share such a remainder at arbitrarily
    late endpoints. No sign assumption on the remainder is needed. -/
theorem bkr_separate (w : rw_marked Q e o f M D P)
    (data : BOData Q e o (BODiv Q e o F)) (out : BOData Q e o H)
    (same : BOAgree Q e o (BODiv Q e o F) H)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (growth : ∀ k, rc_count Q e o k → ∃ b, rc_count Q e o b ∧
      ∀ n x y u z p, rc_count Q e o n → Within Q e o b n →
        BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t G))) n x →
        BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t (BODiv Q e o F)))) n y →
        am_mul Q e o n n u → am_mul Q e o k u z → IntrinsicSum Q x z p → Within Q e o p y) :
    ¬ BKrTogether Q e o G H t := by
  rintro ⟨m,hm,late⟩
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨k,mm⟩ := plus m m
  obtain ⟨l,ke⟩ := plus k e
  have hk := count_add w hm hm mm
  have hl := rc_succ hk ke
  obtain ⟨b,hb,large⟩ := growth l hl
  obtain ⟨n,x,y,r,u,v,a,c,hn,nn,bn,first,last,xr,yr,sq,mu,ba,bc⟩ := late b hb
  have row := bnp_only w (bsp_rough_data w data ht nt)
  obtain ⟨z,mid⟩ := bo_exists w (bo_sum_data w (bo_repeat_data w row)) (rc_null am_refl) hn
  have zy := bkr_agree w data out same ht nt n z y hn nn mid last
  obtain ⟨p,xp⟩ := grp.reversible.onto x y
  have hu := count_mul w hn hn sq
  obtain ⟨q,_,ku⟩ := cd_mul w hk hu
  obtain ⟨j,_,lu⟩ := cd_mul w hl hu
  obtain ⟨s,xj⟩ := plus x j
  have pq := bk_upper w (bq_box_diff w bc ba (an_swap w (bp_swap w xp yr xr))
    (ad_right w grp mm mu mu ku))
  have jp := be_skip w (an_swap w xj) (an_swap w ((ag_rows w am_refl am_refl (am_rev zy)).mp xp))
    (large n x z u j s hn bn first mid sq lu xj)
  exact read_no_back w ⟨u,hu,aq_live w sq nn nn,ad_right w grp ke ku am_one_left lu⟩
    (within_trans w jp pq)

#print axioms BKrTogether
#print axioms bkr_swap
#print axioms bkr_agree
#print axioms bkr_identical
#print axioms bkr_separate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
