import BNgJoint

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

/-- The comparison acts on the same entries and totals as BUClaim.
    The grid implication retains its one-sided size condition. -/
def BNgResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BMvResult Q e o K L ∧
  ∀ A B, Whole Q e o A → Whole Q e o B →
    ∀ h, BUMask Q e o A B h → ¬ SameRow Q h o →
    ((∃ d x, rc_count Q e o d ∧ ¬ SameRow Q d o ∧
      BUCoeff Q e o A B h d x ∧ Smaller Q e o x o) ↔ ∃ u v, rc_count Q e o u ∧ ¬ SameRow Q u o ∧ rc_count Q e o v ∧ ¬ SameRow Q v o ∧
      BClOften Q e o (BUCoeff Q e o A B h) u v) ∧
    (∀ p j d r u v b s l q t, CountPrime Q e o p → ¬ CountDvd Q e o p h →
      rpow_at Q e o p j d → am_mul Q e o p d r →
      BUCoeff Q e o A B h d u → BUCoeff Q e o A B h r v →
      rc_count Q e o u → ¬ SameRow Q u o → rc_count Q e o b → IntrinsicSum Q v b o →
      am_mul Q e o p r s → am_mul Q e o p u l → IntrinsicSum Q l b q → IntrinsicSum Q q e t →
      ∀ n m a z x c y, rc_count Q e o n → ¬ SameRow Q n o →
        am_mul Q e o s n m → BOTotal Q e o (BSmSize Q e o (BUCoeff Q e o A B h)) n a →
        BClLoss Q e o (BUCoeff Q e o A B h) m z x c → am_mul Q e o t c y → Within Q e o a y) ∧
    (∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
      (∀ m a x c, rc_count Q e o m → ¬ SameRow Q m o → BClLoss Q e o G m a x c →
        (¬ SameRow Q c o ↔ ∃ d y, rc_count Q e o d ∧ ¬ SameRow Q d o ∧
          Within Q e o d m ∧ G d y ∧ Smaller Q e o y o)) ∧
      (∀ d x n m a b y c, rc_count Q e o d → ¬ SameRow Q d o → G d x → Smaller Q e o x o →
        rc_count Q e o n → ¬ SameRow Q n o → am_mul Q e o d n m →
        BOTotal Q e o (BSmSize Q e o (BSpRough Q e o d G)) n a →
        BClLoss Q e o G m b y c → Within Q e o a c) ∧
      (∀ l n m a p t b q c x y, rc_count Q e o l → rc_count Q e o n → ¬ SameRow Q n o →
        rc_count Q e o m → ¬ SameRow Q m o → Within Q e o n m →
        BClLoss Q e o G n a p t → BClLoss Q e o G m b q c →
        am_mul Q e o l n x → am_mul Q e o l m y → Within Q e o x t → Within Q e o y c) ∧
      ((∃ d x, rc_count Q e o d ∧ ¬ SameRow Q d o ∧ G d x ∧ Smaller Q e o x o) ↔
       ∃ k, rc_count Q e o k ∧ ¬ SameRow Q k o ∧
        ∀ b, rc_count Q e o b → ∃ m c a v r s, rc_count Q e o m ∧ ¬ SameRow Q m o ∧
          Within Q e o b m ∧ BClLoss Q e o G m r s c ∧ am_mul Q e o m m a ∧
          am_mul Q e o k c v ∧ Within Q e o a v) ∧
      ((∃ d x, rc_count Q e o d ∧ ¬ SameRow Q d o ∧ G d x ∧ Smaller Q e o x o) ↔
       ∀ l, rc_count Q e o l → ∃ b, rc_count Q e o b ∧
        ∀ m r s c y, rc_count Q e o m → ¬ SameRow Q m o → Within Q e o b m →
          BClLoss Q e o G m r s c → am_mul Q e o l m y → Within Q e o y c)) ∧
    ∀ p i C F G c r b s l k t q j H, CountPrime Q e o p → ¬ CountDvd Q e o p h →
      BPySteps Q e o A B h p i C F G → BARead Q e o A B p F c r →
      rc_count Q e o b → IntrinsicSum Q c b s → Within Q e o p s →
      am_mul Q e o i i l → am_mul Q e o b b k → IntrinsicSum Q l k t → Smaller Q e o t p →
      am_mul Q e o p p q → Within Q e o j i → BORepeat Q e o (BUCoeff Q e o A B h) j H →
      BUIndependent Q e o A B i ∧
      (∀ a x u, BClLoss Q e o H q a x u → ¬ SameRow Q u o) ∧
      (∃ k, rc_count Q e o k ∧ ¬ SameRow Q k o ∧
        ∀ b, rc_count Q e o b → ∃ m c a v r s, rc_count Q e o m ∧ ¬ SameRow Q m o ∧
          Within Q e o b m ∧ BClLoss Q e o H m r s c ∧ am_mul Q e o m m a ∧
          am_mul Q e o k c v ∧ Within Q e o a v) ∧
      (∀ l, rc_count Q e o l → ∃ b, rc_count Q e o b ∧
        ∀ m r s c y, rc_count Q e o m → ¬ SameRow Q m o → Within Q e o b m →
          BClLoss Q e o H m r s c → am_mul Q e o l m y → Within Q e o y c)

theorem bng_result (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BNgResult Q e o K L := by

  refine ⟨bmv_result w sol ee kc lc,?_⟩
  intro A B hA hB h mask nh
  refine ⟨bng_zero w hA hB mask nh,?_,?_,?_⟩
  · intro p j d r u v b s l q t hp keep pow pr du rv hu nu hb vb ps pu lb qt
    exact bng_base w hA hB mask hp keep pow pr du rv hu nu hb vb ps pu lb qt
  · intro i G path
    have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
    have unit := bk_unit w (show BUCoeff Q e o A B h e e from bu_start am_refl am_refl) path
    refine ⟨fun _ _ _ _ hm nm loss => bng_cut w data unit hm nm loss,?_,?_,
      bng_growth w hA hB mask nh path⟩
    · intro d x n m a b y c hd nd dx neg hn nn dn cost loss
      exact bng_rough w hA hB mask path hd nd dx neg hn nn dn cost loss
    intro l n m a p t b q c x y hl hn nn hm nm le old loss ln lm bound
    exact bng_rate w hA hB mask path hl hn nn hm nm le old loss ln lm bound
  intro p i C F G c r b s l k t q j H hp keep steps read hb cb cover ii bb lk small pp ji path
  exact bng_joint w hA hB mask nh hp keep steps read hb cb cover ii bb lk small pp ji path

/-- The locked input. Record the result only after constructing it. -/
theorem bng_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BNgResult Q e o K L ∧ hs_member K L (BNgResult Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := bng_result w sol ee kc lc
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BNgResult
#print axioms bng_result
#print axioms bng_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
