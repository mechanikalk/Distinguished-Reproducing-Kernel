import BYlOuter
import BYlBound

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

/-- Read only the first t prime columns while keeping the original
    endpoint n inside each column. -/
theorem bym_prefix (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hm : rc_count Q e o m) (hc : rc_count Q e o c) (hk : rc_count Q e o k)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (test : ∀ i u, rc_count Q e o i → ¬ SameRow Q i o → Smaller Q e o i n →
      BOTotal Q e o F i u → BEBox Q e o m k i u ∨ ∀ y, am_mul Q e o m u y → Box Q e o y c)
    (sn : Within Q e o t n) (hr : rc_count Q e o r) (rm : am_mul Q e o r m j)
    (nn' : am_mul Q e o n n a) (ka : am_mul Q e o k a b) (cn : am_mul Q e o c n s)
    (rs : am_mul Q e o r s z) (bz : IntrinsicSum Q b z h)
    (tally : BOScan Q e o (BFsKeep Q o (CountPrime Q e o) (BAOnes Q e)) o t l)
    (hl' : am_mul Q e o h l y)
    (abs : BOScan Q e o (BSmSize Q e o (BLAt Q e o F
      (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (BAOnes Q e)) n)) o t u) :
    ∃ x, am_mul Q e o j u x ∧ Box Q e o x y := by
  have hb := count_mul w hk (count_mul w hn hn nn') ka
  have hz := count_mul w hr (count_mul w hc hn cn) rs
  have hh := count_add w hb hz bz
  have hj := count_mul w hr hm rm
  obtain ⟨x,ju,scan⟩ := bmd_slice_scan w hj abs
  have restrict : ∀ T : X → X → Prop, BOScan Q e o T o t x →
      BOScan Q e o (fun d v => Within Q e o d n ∧ T d v) o t x :=
    fun T read => bqr_scan (G:=fun d v => Within Q e o d n ∧ T d v) w
      (fun _ _ _ _ dn hit => ⟨within_trans w dn sn,hit⟩) read
  refine ⟨x,ju,byj_sum w hh ?_ (restrict _ scan) tally hl'⟩
  rintro d v hd nd ⟨dn,t,⟨ht,q,⟨i,g,hit,obs,ig⟩,sign⟩,jt⟩
  obtain ⟨a₁,jq,_⟩ := am_total w (cd_axis w hj) q
  have cost : Box Q e o a₁ h ∧ (¬ CountPrime Q e o d → SameRow Q a₁ o) := by
    rcases hit with ⟨⟨prime,large⟩,ie⟩|⟨_,io⟩
    · obtain ⟨b₁,hb₁,order⟩ := rc_distance w hr hd
      have rd := order.resolve_right (fun dr => large ⟨b₁,hb₁,dr⟩)
      have qg := am_congr w ig am_one_left ie am_refl
      exact ⟨byl_price w data hm hc hk hn nn test prime dn hr ⟨b₁,hb₁,rd⟩ obs rm
        (am_move w jq am_refl qg am_refl) nn' ka cn rs bz,fun no => (no prime).elim⟩
    have ao := (am_zero w jq).mpr (.inr ((am_zero w ig).mpr (.inl io)))
    exact ⟨⟨o,rc_null am_refl,⟨h,hh,an_swap w ((rc_add_zero w am_refl).mpr am_refl)⟩,.inl ao⟩,
      fun _ => ao⟩
  rcases sign with qt|tq
  · have av := am_congr w jq jt am_refl qt
    exact ⟨bo_box w av cost.1,fun no => am_trans (am_rev av) (cost.2 no)⟩
  have va := ag_distrib w tq jt jq (am_zero_right w (cd_axis w hj))
  exact ⟨be_neg w (an_swap w va) cost.1,fun no => (rc_add_zero w (cost.2 no)).mp va⟩

#print axioms bym_prefix
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
