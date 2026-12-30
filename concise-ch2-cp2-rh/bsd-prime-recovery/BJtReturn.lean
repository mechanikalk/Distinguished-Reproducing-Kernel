import BJtPair
import BJtBand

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

/-- For each equation one saving applies across all depths. The test and
    the estimates refer to the same least divisor, including for the two
    selections separated by the last actual insertion. -/
def BJtResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BIcResult Q e o K L ∧
  ∀ A B, Whole Q e o A → Whole Q e o B →
    ∀ h, BUMask Q e o A B h → ¬ SameRow Q h o →
    ∃ d s t, rc_count Q e o d ∧ ¬ SameRow Q d o ∧ IntrinsicSum Q d e s ∧
      rc_count Q e o t ∧ ¬ SameRow Q t o ∧ BMvGap Q e o A B h d s t ∧
    (∀ q i j, IntrinsicSum Q e e q → rc_count Q e o i → IntrinsicSum Q i e j →
      BUIndependent Q e o A B j →
      ∃ C F x y R S l k z, BVPick Q e o A B i C F ∧ BUPoint Q e o A B x y ∧
        BUFree Q e o A B C x ∧ BVPick Q e o A B j (BUSpan Q e o A B C x) (BVInsert Q F x y) ∧
        IntrinsicSum Q z y o ∧ BCuDouble Q e o A B x z y R S ∧
        BCuCorners Q e o A B i C F R ∧
        BCuCorners Q e o A B j (BUSpan Q e o A B C x) (BVInsert Q F x y) S ∧
        rpow_at Q e o q i l ∧ rpow_at Q e o q j k ∧
        ∀ G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
          BORepeat Q e o (BUCoeff Q e o A B h) j (BODiv Q e o G) ∧
          (∀ b n t, rpow_at Q e o q b n → am_mul Q e o q n t →
            BSgMeet Q e o A B q t C (BODiv Q e o G) x y) ∧
          ∃ r, rc_count Q e o r ∧ ¬ SameRow Q r o ∧ BMvGap Q e o A B h d s r ∧
            (∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p r →
              BPyStep Q e o A B p F G x y ∧
              (∃ m n c d r s, am_mul Q e o p p m ∧ am_mul Q e o p p n ∧
                CountRead Q e o (BVLeft Q e o A B p R) m c r ∧
                CountRead Q e o (BVLeft Q e o A B p S) n d s ∧ IntrinsicSum Q d l c) ∧
              ∀ a, (BCuTrace Q e o A B l R p a ↔ BCuTrace Q e o A B k S p a) ∧
                (BCuTrace Q e o A B k S p a ↔ BUCoeff Q e o A B h p a)) ∧
            (∀ a, rc_count Q e o a → ∃ u, BIcProduct Q e o r a u) ∧
            ∀ a u, BIcProduct Q e o r a u →
              ∃ v, BJtMeet Q e o (BCuTrace Q e o A B l R) u v ∧
                BJtMeet Q e o (BCuTrace Q e o A B k S) u v ∧
                BJtMeet Q e o (BUCoeff Q e o A B h) u v ∧
                (∀ b, rc_count Q e o b →
                  (BOFades Q e o (BFsKeep Q o (CountDvd Q e o v) (BUCoeff Q e o A B h)) b ↔
                    BOFades Q e o (BUCoeff Q e o A B h) b)) ∧
                BJtEstimate Q e o d s a v (BUCoeff Q e o A B h)) ∧
    ∀ t, rc_count Q e o t → ¬ SameRow Q t o → BMvGap Q e o A B h d s t →
      (∀ j u, BIcProduct Q e o t j u →
        (∃ v, BJtMeet Q e o (BUCoeff Q e o A B h) u v) ∧
        ∀ v, BJtMeet Q e o (BUCoeff Q e o A B h) u v →
          (∀ z, BJtMeet Q e o (BUCoeff Q e o A B h) u z → SameRow Q v z) ∧
          (∀ n, am_mul Q e o u u n → CountDvd Q e o v n) ∧
          (∀ i, rc_count Q e o i →
            (BOFades Q e o (BFsKeep Q o (CountDvd Q e o v) (BUCoeff Q e o A B h)) i ↔
              BOFades Q e o (BUCoeff Q e o A B h) i)) ∧
          BJtEstimate Q e o d s j v (BUCoeff Q e o A B h)) ∧
      ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
        ∀ k, rc_count Q e o k → ¬ SameRow Q k o →
        ∃ b, rc_count Q e o b ∧ ∀ m, rc_count Q e o m → ¬ SameRow Q m o → Within Q e o b m →
          (∃ j u v x y a, BIcProduct Q e o t j u ∧ BJtMeet Q e o (BUCoeff Q e o A B h) u v ∧
            rpow_at Q e o d j x ∧ rpow_at Q e o s j y ∧ am_mul Q e o x m a ∧ Within Q e o a y) ∧
          ∀ j u v x y a c H n z, BIcProduct Q e o t j u → BJtMeet Q e o (BUCoeff Q e o A B h) u v →
            rpow_at Q e o d j x → rpow_at Q e o s j y → am_mul Q e o x m a → Within Q e o a y →
            am_mul Q e o v m c →
            BORepeat Q e o (BFsKeep Q o (CountDvd Q e o v) (BUCoeff Q e o A B h)) i H →
            rc_count Q e o n → Within Q e o n c → BOTotal Q e o H n z → BEBox Q e o k e n z

theorem bjt_result (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BJtResult Q e o K L := by
  refine ⟨bic_result w sol ee kc lc,?_⟩
  intro A B hA hB h mask nh
  obtain ⟨d,s,t,hd,nd,ds,ht,nt,gap⟩ := bmv_gap w hA hB mask nh
  refine ⟨d,s,t,hd,nd,ds,ht,nt,gap,
    fun _ _ _ two hi ij => bjt_pair w hA hB mask nh hd ds ht nt gap two hi ij,?_⟩
  intro t ht nt gap
  refine ⟨?_,fun _ _ path _ hk nk => bjt_band w hA hB mask nh hd nd ds ht nt gap path hk nk⟩
  intro j u prod
  obtain ⟨v,least,_⟩ := bjt_induct w hA hB mask hd ds gap prod
  refine ⟨⟨v,least⟩,?_⟩
  intro z meet
  exact ⟨fun _ => bjt_unique w meet,fun _ => bjt_below w (bic_data w prod).2.1 meet,
    bjt_fixed w hA hB mask hd ds gap prod meet⟩

/-- The locked input. Record the result only after constructing it. -/
theorem bjt_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BJtResult Q e o K L ∧ hs_member K L (BJtResult Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := bjt_result w sol ee kc lc
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BJtResult
#print axioms bjt_result
#print axioms bjt_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
