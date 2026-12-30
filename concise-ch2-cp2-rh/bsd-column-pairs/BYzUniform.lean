import BYzShift
import BYzSave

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

/-- Each depth has a common endpoint cutoff for all retained primes.
    For small primes use the earlier ratio bound. For large primes
    the cost of omission is controlled by the original square sum. -/
theorem byz_uniform (w : rw_marked Q e o f M D P) (hB : Whole Q e o B)
    (mask : BUMask Q e o o B h) (path : BORepeat Q e o (BUCoeff Q e o o B h) i G)
    (thin : BOThin Q e o G) :
    ∀ k, rc_count Q e o k → ¬ SameRow Q k o →
    ∃ N, rc_count Q e o N ∧ ∀ n, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o N n →
      ∀ p g H x, CountPrime Q e o p → ¬ CountDvd Q e o p h →
        am_mul Q e o p h g → BORepeat Q e o (BUCoeff Q e o o B g) i H →
        BOTotal Q e o H n x → BEBox Q e o k e n x := by
  have ho : Whole Q e o o := .inl (rc_null am_refl)
  have data := (bo_layer w (bu_reading w ho hB mask).1 path).2
  have grp := an_group w
  have add := grp.reversible.toProbeSum.total
  have he := count_one w
  intro k hk nk
  obtain ⟨b,hb,small⟩ := bmv_forward w data thin hk nk
  obtain ⟨u,two⟩ := add e e
  have hu := rc_succ he two
  have nu := ri_two_live w two
  obtain ⟨j,hj,uk⟩ := cd_mul w hu hk
  obtain ⟨m,hm,tail⟩ := (be_after w).mp thin j hj (aq_live w uk nu nk)
  obtain ⟨v,hv,early⟩ := be_prefix w data hj hm
  obtain ⟨r,ve⟩ := add v e
  have hr := rc_succ hv ve
  have bound : ∀ x y, rc_count Q e o x → BOTotal Q e o G x y → BEBox Q e o j r x y := by
    intro x y hx read
    rcases hs_row_cases w x o with xo|nx
    · exact be_blank w hj hr xo read
    obtain ⟨q,hq,xm|mx⟩ := rc_distance w hx hm
    · exact be_more w hx ⟨e,he,ve⟩ (early x y hx nx ⟨q,hq,xm⟩ read)
    exact be_more w hx ⟨v,hv,an_swap w ve⟩ (tail x y hx nx ⟨q,hq,mx⟩ read)
  obtain ⟨T,hT,save⟩ := byz_save w hB mask hr
  obtain ⟨l,hl,bT⟩ := cd_mul w hb hT
  obtain ⟨N,lm⟩ := add l m
  refine ⟨N,count_add w hl hm lm,?_⟩
  intro n hn nn late p g H t hp keep ph right obs
  obtain ⟨a,ab,ha,box,out,rel⟩ := bmv_filter w ho hB mask path hp keep ph right
  obtain ⟨q,hq,pT|Tp⟩ := rc_distance w hp.1 hT
  · refine small p a H n t hp ha box out rel hn nn ?_ obs
    intro c pb
    have cl := be_mono w hb ⟨q,hq,pT⟩ (aq_comm w pb (cd_axis w hb)) bT
    exact within_trans w cl (within_trans w ⟨m,hm,lm⟩ late)
  obtain ⟨c,d,s,hc,cost,ce,rd,sp⟩ := save p a hp keep ⟨q,hq,Tp⟩ ab
  obtain ⟨x,orig⟩ := (bo_sum_data w (bo_sum_data w data)).1 n hn nn
  obtain ⟨y,ty⟩ := grp.reversible.onto t x
  have delta := byz_shift w data out hp ha rel hc cost ce hr rd sp hj hn nn
    (fun _ _ hx _ => bound _ _ hx) orig obs ty
  have first := tail n x hn nn (within_trans w ⟨l,hl,an_swap w lm⟩ late) orig
  exact be_reduce w hu nu hk he hn (bo_signed w (bo_sum_data w out) obs) uk
    (am_one_right w (cd_axis w hu)) (be_diff w hj he he first delta ty two)

#print axioms byz_uniform
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
