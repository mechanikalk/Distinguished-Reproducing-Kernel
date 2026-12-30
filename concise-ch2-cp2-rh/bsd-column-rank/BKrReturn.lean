import BKrDirect
import BKrMixed
import BKrOnly
import BCdReturn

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

/-- One equation, layer and exclusion throughout. Only the last
    implication uses fading, at least one pass after the later column's layer. -/
def BKrCore (Q : X → X → Prop) (e o : X) : Prop :=
  ∃ d, IntrinsicSum Q e e d ∧ CountPrime Q e o d ∧
  ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →
    ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
    ∀ j H, BORepeat Q e o G j H →
    ∃ g k s, rc_count Q e o g ∧ ¬ SameRow Q g o ∧ rc_count Q e o k ∧ ¬ SameRow Q k o ∧
      rc_count Q e o s ∧ ¬ SameRow Q s o ∧
      ∀ t, rc_count Q e o t → ¬ SameRow Q t o → CountDvd Q e o s t →
    BKrBand Q e o G H t g k ∧
    (BUIndependent Q e o A B e ↔ ∃ n y z, rc_count Q e o n ∧
      BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t (BODiv Q e o H)))) n y ∧
      BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t (BHwCut Q e o A B h d i G)))) n z ∧
      Smaller Q e o y z) ∧
    (BUIndependent Q e o A B e ↔ ∀ m, rc_count Q e o m →
    ∃ b, rc_count Q e o b ∧ ∀ n x y z u v q, rc_count Q e o n → ¬ SameRow Q n o →
      Within Q e o b n →
      BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t G))) n x →
      BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t (BODiv Q e o H)))) n y →
      BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t (BHwCut Q e o A B h d i G)))) n z →
      IntrinsicSum Q x u y → am_mul Q e o m u v → IntrinsicSum Q x v q → Smaller Q e o q z) ∧
    (BUIndependent Q e o A B e ↔ ∀ m, rc_count Q e o m →
    ∃ b, rc_count Q e o b ∧ ∀ n y z u v p, rc_count Q e o n → ¬ SameRow Q n o →
      Within Q e o b n →
      BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t (BODiv Q e o H)))) n y →
      BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t (BHwCut Q e o A B h d i G)))) n z →
      am_mul Q e o n n u → am_mul Q e o m u v → IntrinsicSum Q y v p → Smaller Q e o p z) ∧
    (¬ BUIndependent Q e o A B e ↔ ∀ m, rc_count Q e o m →
    ∃ b, rc_count Q e o b ∧ ∀ n y z u v p, rc_count Q e o n → ¬ SameRow Q n o →
      Within Q e o b n →
      BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t (BODiv Q e o H)))) n y →
      BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t (BHwCut Q e o A B h d i G)))) n z →
      am_mul Q e o n n u → am_mul Q e o m u v → IntrinsicSum Q z v p → Smaller Q e o p y) ∧
    (∀ m b, rc_count Q e o m → rc_count Q e o b →
    ∃ n y z u v p, rc_count Q e o n ∧ ¬ SameRow Q n o ∧ Within Q e o b n ∧
      BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t (BODiv Q e o H)))) n y ∧
      BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t (BHwCut Q e o A B h d i G)))) n z ∧
      am_mul Q e o n n u ∧ am_mul Q e o m u v ∧ IntrinsicSum Q y p z ∧ ¬ Box Q e o p v) ∧
    ∀ a c q l, IntrinsicSum Q i j a → IntrinsicSum Q a e c → IntrinsicSum Q c e q → Within Q e o q l →
    BOFades Q e o (BUCoeff Q e o A B h) l →
    ∀ m b, rc_count Q e o m → rc_count Q e o b →
    ∃ n y z r u v a c, rc_count Q e o n ∧ ¬ SameRow Q n o ∧ Within Q e o b n ∧
      BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t (BODiv Q e o H)))) n y ∧
      BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t (BHwCut Q e o A B h d i G)))) n z ∧
      BCdRest Q e o t (BODiv Q e o H) n r ∧
      BOTotal Q e o (BODiv Q e o (BSpRough Q e o t (BODiv Q e o H))) n a ∧
      IntrinsicSum Q y r a ∧ IntrinsicSum Q z r c ∧
      am_mul Q e o n n u ∧ am_mul Q e o m u v ∧ Box Q e o a u ∧ ¬ Box Q e o c v

theorem bkr_result (w : rw_marked Q e o f M D P) (bounds : BKrAcross Q e o) : BKrCore Q e o := by
  obtain ⟨d,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have oe := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  have prime : CountPrime Q e o d :=
    ⟨rc_succ (count_one w) two,ri_two_live w two,fun ne => am_one_live w (rc_injective w two oe ne),
      fun _ _ ha hb => factor_two w ha hb two⟩
  refine ⟨d,two,prime,?_⟩
  intro A B h hA hB mask nh i G path j H walk
  have out := (bo_layer w (bo_layer w (bu_reading w hA hB mask).1 path).2 walk).2
  obtain ⟨g,k,s,hg,ng,hk,nk,hs,ns,rule⟩ := bounds A B h hA hB mask nh i G path j H walk
  refine ⟨g,k,s,hg,ng,hk,nk,hs,ns,?_⟩
  intro t ht nt st
  obtain ⟨band,growth⟩ := rule t ht nt st
  have rank := bkr_rank w hA hB mask nh two prime path out ht nt hg ng hk band
  have signs := bkr_sign w hA hB mask nh two prime path out ht nt hg ng hk band growth
  refine ⟨band,rank.1,rank.2,signs.1,signs.2,?_,
    bkr_mixed w hA hB mask nh two prime path walk ht nt hg ng hk band growth⟩
  have often : ∀ b, rc_count Q e o b → ∃ n, rc_count Q e o n ∧ ¬ SameRow Q n o ∧
      Within Q e o b n ∧ rc_count Q e o n := by
    intro b hb
    obtain ⟨n,bn⟩ := (an_group w).reversible.toProbeSum.total b e
    exact ⟨n,rc_succ hb bn,roc_live w hb bn,⟨e,count_one w,bn⟩,rc_succ hb bn⟩
  intro m b hm hb
  obtain ⟨n,y,z,u,v,p,hn,nn,bn,_,details⟩ :=
    bkr_escape w hA hB mask nh two prime path out ht nt hg ng hk band growth often m b hm hb
  exact ⟨n,y,z,u,v,p,hn,nn,bn,details⟩

/-- Keep the earlier results on the same unit, origin and tables. -/
def BKrResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BCdResult Q e o K L ∧ BKrIdentity Q e o ∧ BKrOnly Q e o ∧ BKrCore Q e o

/-- The locked input. Record the result only after constructing it. -/
theorem bkr_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BKrResult Q e o K L ∧ hs_member K L (BKrResult Q e o K L) := by
  obtain ⟨unit,all⟩ := bkr_direct given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨o,K,L,origin,sol,bound,_,_,_,_,_,w,kc,lc⟩ := all e ee
  have proof : BKrResult Q e o K L :=
    ⟨⟨⟨⟨⟨blo_result w sol ee kc lc,bdr_result w⟩,blj_result w (fun _ _ _ _ => blj_prime w)⟩,
      bwy_result w (bwy_bound w)⟩,bcd_result w (bcd_drift w)⟩,bound.2,bkr_only w bound.2,bkr_result w bound.1⟩
  exact ⟨o,K,L,origin,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BKrCore
#print axioms bkr_result
#print axioms BKrResult
#print axioms bkr_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
