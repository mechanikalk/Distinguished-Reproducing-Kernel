import BPtSums
import BPtError
import BPtRank
import BPtJoint
import BPtSingle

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

/-- The same coefficient supplies both readings. All the quantifiers
    over earlier marks retain their actual depth and history. -/
def BPtResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BNgResult Q e o K L ∧
  (∀ A B h F G c p a n d, BPtGap Q e o A B h F G c p a n d →
    (∀ b, IntrinsicSum Q c c b → IntrinsicSum Q b d p) ∧
    ∃ t u m s r b j y z l,
      IntrinsicSum Q n e t ∧ IntrinsicSum Q m e u ∧
      am_mul Q e o p p s ∧ am_mul Q e o p p r ∧
      CountRead Q e o (fun i => BVLeft Q e o A B p F i ∧ ¬ SameRow Q i t) s b y ∧
      CountRead Q e o (fun i => BVLeft Q e o A B p F i ∧ ¬ SameRow Q i u) r j z ∧
      SameRow Q b j ∧ am_mul Q e o p d l ∧ IntrinsicSum Q z l y ∧
      IntrinsicSum Q t l u) ∧
  ∀ A B, Whole Q e o A → Whole Q e o B →
    ∀ h, BUMask Q e o A B h → ¬ SameRow Q h o →
    ∃ j, IntrinsicSum Q e e j ∧ CountPrime Q e o j ∧
    (∀ x y z v, BUPoint Q e o A B x y → IntrinsicSum Q y z o → IntrinsicSum Q z v y →
      (BPoAt Q e o j j x ↔ ¬ BPoClear Q e o j v)) ∧
    (BUIndependent Q e o A B e ↔
      ∃ x y, BPtSeen Q e o A B h j (fun _ _ => False) (BUCoeff Q e o A B h) x y) ∧
    (∀ F G x y, BPtSeen Q e o A B h j F G x y →
      BUPoint Q e o A B x y ∧ BPoAt Q e o j j x) ∧
    (∀ C F G u l H, BORepeat Q e o (BUCoeff Q e o A B h) l H →
      BPtRoom Q e o A B h j C F G u →
      (BOFades Q e o (BUCoeff Q e o A B h) l ↔ BPtCheck Q e o A B h j C F G H u)) ∧
    (∀ l H i C, BORepeat Q e o (BUCoeff Q e o A B h) l H →
      rc_count Q e o i → IntrinsicSum Q i e l → BUChain Q e o A B l C →
      ∃ k F V s t r G, BInPoles Q e o A B j k l C F V ∧ BVList Q e o A B l F ∧
        BCuList Q e o A B s V ∧ IntrinsicSum Q s e t ∧ rpow_at Q e o j l t ∧
        (∀ x y, F x y → V x y) ∧
        (∀ x y, V x y → C x ∧ (BPtSeen Q e o A B h j F H x y ↔ BVFresh Q F x)) ∧
        rpow_at Q e o j i r ∧ IntrinsicSum Q r r t ∧
        BInStack Q e o (BUCoeff Q e o A B h) i G ∧
        BInRead Q e o j i l (BUCoeff Q e o A B h) G ∧
        ∀ v b, ZRational Q e o v → BPoClear Q e o j v → rc_count Q e o b →
          BVOutside Q e o (fun p => BInGrid Q e o A B h l r t V G p ∧
            BPtMarks Q e o A B h V v b p)) ∧
    (∀ l H i, BORepeat Q e o (BUCoeff Q e o A B h) l H →
      rc_count Q e o i → IntrinsicSum Q i e l →
      (BUIndependent Q e o A B e ↔
      ∃ F V s t r G, BVList Q e o A B l F ∧
        BCuList Q e o A B s V ∧ IntrinsicSum Q s e t ∧ rpow_at Q e o j l t ∧
        (∀ x y, F x y → V x y) ∧
        (∀ x y, V x y →
          BPtSeen Q e o A B h j (fun _ _ => False) (BUCoeff Q e o A B h) x y ∧
          (BPtSeen Q e o A B h j F H x y ↔ BVFresh Q F x)) ∧
        rpow_at Q e o j i r ∧ IntrinsicSum Q r r t ∧
        BInStack Q e o (BUCoeff Q e o A B h) i G ∧
        BInRead Q e o j i l (BUCoeff Q e o A B h) G ∧
        ∀ v b, ZRational Q e o v → BPoClear Q e o j v → rc_count Q e o b →
          BVOutside Q e o (fun p => BInGrid Q e o A B h l r t V G p ∧
            BPtMarks Q e o A B h V v b p))) ∧
    ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
    (∀ k, rc_count Q e o k → ¬ SameRow Q k o →
      (∃ b, rc_count Q e o b ∧ ∀ A B h F I c p a n d v u x y z s,
      rc_count Q e o c → ¬ SameRow Q c o → Within Q e o b c →
      BPtGap Q e o A B h F I c p a n d →
      BKAt Q e o G n p v → BOTotal Q e o G c u →
      am_mul Q e o d v x → am_mul Q e o p u y → am_mul Q e o d y z →
      am_mul Q e o n n s →
      ∃ r t, IntrinsicSum Q x r z ∧ am_mul Q e o k r t ∧ Box Q e o t s) ∧
      (∃ b, rc_count Q e o b ∧ ∀ A B h F I c p a n d v x y s z l,
      Within Q e o b c → BPtGap Q e o A B h F I c p a n d →
      IntrinsicSum Q c c z → am_mul Q e o z c l → Within Q e o l p →
      BKAt Q e o G n p v → am_mul Q e o d v x → am_mul Q e o p v y →
      am_mul Q e o n n s →
      ∃ r t, IntrinsicSum Q x r y ∧ am_mul Q e o k r t ∧ Box Q e o t s)) ∧
    (∀ l, IntrinsicSum Q i e l → (BUIndependent Q e o A B l ↔ ∃ C F x, BVPick Q e o A B i C F ∧
      BULive Q e o A B x ∧ BPtStep Q e o A B h j C F G x)) ∧
    (∀ C F x, BVPick Q e o A B i C F → BULive Q e o A B x →
      (BUFree Q e o A B C x ↔ BPtStep Q e o A B h j C F G x)) ∧
    ∀ F, BVList Q e o A B i F →
      (∃ b, rc_count Q e o b ∧ ∀ c t, rc_count Q e o c → ¬ SameRow Q c o →
      Within Q e o b c → rc_count Q e o t →
      ∃ p a n d, ¬ Within Q e o p t ∧ BPtGap Q e o A B h F G c p a n d) ∧
      (∀ x y, BPtSeen Q e o A B h j F G x y ↔
        BUPoint Q e o A B x y ∧ BPoAt Q e o j j x ∧ BVFresh Q F x) ∧
      ∀ l H, BORepeat Q e o (BUCoeff Q e o A B h) l H →
        (BOFades Q e o (BUCoeff Q e o A B h) l ↔ BPtSmall Q e o A B h F G H)

theorem bpt_result (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BPtResult Q e o K L := by
  refine ⟨bng_result w sol ee kc lc,?_,?_⟩
  · intro A B h F G c p a n d gap
    exact ⟨fun _ cc => bpt_exact w gap cc,bpt_sums w gap⟩
  intro A B hA hB h mask nh
  obtain ⟨j,two,prime,_⟩ := ((bu_mask w hA hB).2 h mask).2.1
  refine ⟨j,two,prime,?_,bpt_first w two prime hA hB mask nh,?_,?_,?_,?_,?_⟩
  · exact fun _ _ _ _ pt yz zv => bpt_pole w two prime hA hB pt yz zv
  · exact fun _ _ _ _ seen => bpt_recover w two prime hA hB seen
  · exact fun _ _ _ _ _ _ test room => bpt_joint w prime hA hB mask nh test room
  · exact fun _ _ _ _ path hi il chain => bpt_cube w two prime hA hB mask nh path hi il chain
  · exact fun _ _ _ path hi il => bpt_single w two prime hA hB mask nh path hi il
  intro i G path
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have small := bcv_first w hA hB mask nh path
  refine ⟨?_,?_,?_,?_⟩
  · exact fun _ hk nk => ⟨bpt_error w data small hk nk,bpt_remainder w data small hk nk⟩
  · exact fun _ il => bpt_rank w two prime hA hB mask nh path il
  · exact fun _ _ _ pick live => bpt_step w two prime hA hB mask nh path pick live
  intro F list
  exact ⟨bpt_access w hA hB mask nh path list,
    fun _ _ => bpt_same w two prime hA hB mask nh path list,
    fun _ _ test => bpt_test w hA hB mask nh path list test⟩

/-- The locked input. Record the result only after constructing it. -/
theorem bpt_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BPtResult Q e o K L ∧ hs_member K L (BPtResult Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := bpt_result w sol ee kc lc
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BPtResult
#print axioms bpt_result
#print axioms bpt_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
