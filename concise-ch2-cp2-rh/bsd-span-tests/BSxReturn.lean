import BSxJoint
import BSxInside
import BSxOmit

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

/-- Keep the selection, the two positions and the size comparison
    on the two actual consecutive layers of one coefficient. -/
def BSxResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BPtResult Q e o K L ∧
  (∀ A B h F H x y z c p a n d q, IntrinsicSum Q y z o →
    ¬ BPtMark Q e o A B h (BVInsert Q F x y) H x y z c p a n d q) ∧
  (∀ j, CountPrime Q e o j → ∀ A B h C F G H x y,
    (BSxKeep Q e o A B h j C F G H x y → ¬ C x) ∧
    (BSxStep Q e o A B h j C F G H x y → BUFree Q e o A B C x)) ∧
  ∀ A B, Whole Q e o A → Whole Q e o B →
    ∀ h, BUMask Q e o A B h → ¬ SameRow Q h o →
    ∃ j, IntrinsicSum Q e e j ∧ CountPrime Q e o j ∧
    (∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
      ∀ k, rc_count Q e o k → ¬ SameRow Q k o →
        ∃ b, rc_count Q e o b ∧ ∀ p g H q t,
          CountPrime Q e o p → ¬ CountDvd Q e o p h → Within Q e o b p →
          am_mul Q e o p h g → BORepeat Q e o (BUCoeff Q e o A B g) i H →
          am_mul Q e o p p q → am_mul Q e o q p t →
          ∃ N R a, BUCount Q e o A B p N ∧ IntrinsicSum Q e p R ∧ IntrinsicSum Q N a R ∧
            BUCoeff Q e o A B h p a ∧
            ∀ n x y z, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o n t →
              BOTotal Q e o G n x → BOTotal Q e o H n y → IntrinsicSum Q y z x →
              ∃ u v r s, BKAt Q e o G n p u ∧ BKAt Q e o G n q v ∧
                am_mul Q e o a u r ∧ am_mul Q e o p v s ∧ IntrinsicSum Q z s r ∧
                BEBox Q e o k e n s ∧
                (∀ c d, ¬ SameRow Q c o → Within Q e o b c → CountDivision Q e o p n c d →
                  ∃ X' Y' Z' L', BOTotal Q e o G c X' ∧ am_mul Q e o p X' Y' ∧ am_mul Q e o a Y' Z' ∧
                    IntrinsicSum Q z L' Z' ∧ BEBox Q e o k e n L') ∧
                (SameRow Q N R → BEBox Q e o k e n z) ∧
                (Within Q e o n q → Box Q e o a e → BEBox Q e o k e n z) ∧
                ∀ c d m l, rc_count Q e o c → Within Q e o b c →
                  rc_count Q e o d → Box Q e o a d → am_mul Q e o d c m → Within Q e o m p →
                  am_mul Q e o p c l → Within Q e o n l → BEBox Q e o k e n z) ∧
    (∀ l H, BORepeat Q e o (BUCoeff Q e o A B h) l H →
      ∀ k, rc_count Q e o k → ¬ SameRow Q k o →
        ∃ m r s i E b, am_mul Q e o j k m ∧ am_mul Q e o j m r ∧ am_mul Q e o j j s ∧
          am_mul Q e o s r i ∧ am_mul Q e o i j E ∧ rc_count Q e o b ∧
          ∀ c, rc_count Q e o c → ¬ SameRow Q c o → Within Q e o b c →
            ∃ u y t, BOTotal Q e o H c u ∧ am_mul Q e o m u y ∧ am_mul Q e o c c t ∧
            ((∀ F p a n d q v x g z, BPtGap Q e o A B h F H c p a n d →
              am_mul Q e o j d q → Within Q e o p q → BKAt Q e o H n p v →
              am_mul Q e o d v x → am_mul Q e o E x g → am_mul Q e o n n z → Box Q e o g z →
              Box Q e o y t) ∧
            (Box Q e o y t →
              ∀ F p a n d v x g z, BPtGap Q e o A B h F H c p a n d → BKAt Q e o H n p v →
                am_mul Q e o d v x → am_mul Q e o k x g → am_mul Q e o n n z → Box Q e o g z))) ∧
    ∀ i l, rc_count Q e o i → IntrinsicSum Q i e l →
      (∃ G H, BORepeat Q e o (BUCoeff Q e o A B h) i G ∧
        BORepeat Q e o (BUCoeff Q e o A B h) l H) ∧
      ∀ G H, BORepeat Q e o (BUCoeff Q e o A B h) i G →
        BORepeat Q e o (BUCoeff Q e o A B h) l H →
      (BUIndependent Q e o A B l ↔
        ∃ C F u y, BVPick Q e o A B i C F ∧ BSxStep Q e o A B h j C F G H u y) ∧
      ((BUIndependent Q e o A B l ∧ BOFades Q e o (BUCoeff Q e o A B h) l) ↔
        ∃ C F u y, BVPick Q e o A B i C F ∧ BSxSmall Q e o A B h j C F G H u y ∧
          ∀ t, BUSpan Q e o A B C u t → ¬ C t →
            ∃ v b, BUSpan Q e o A B C t v ∧ BSxSmall Q e o A B h j C F G H v b) ∧
      (∀ C F, BVPick Q e o A B i C F → ¬ SameRow Q i o →
        ∃ I u y, BUClosed Q e o A B I ∧
          (∃ r₁ S₁ x a, IntrinsicSum Q r₁ e i ∧ BVPick Q e o A B r₁ I S₁ ∧
            BUPoint Q e o A B x a ∧ BUFree Q e o A B I x ∧ ¬ BUSpan Q e o A B I u x ∧
            (∀ z, C z ↔ BUSpan Q e o A B I x z) ∧ (∀ z b, F z b ↔ BVInsert Q S₁ x a z b)) ∧
          C u ∧ BPtSeen Q e o A B h j F G u y ∧
          (∀ x, BUSpan Q e o A B I u x → C x) ∧
          BSxKeep Q e o A B h j I F G H u y ∧ ¬ BSxKeep Q e o A B h j C F G H u y ∧
          BSxStep Q e o A B h j I F G H u y ∧ ¬ BSxStep Q e o A B h j C F G H u y ∧
          ¬ BUFree Q e o A B C u ∧ ¬ BSxSmall Q e o A B h j C F G H u y ∧
          BPtRoom Q e o A B h j I (BVInsert Q F u y) H u ∧
          (BOFades Q e o (BUCoeff Q e o A B h) l ↔ BSxSmall Q e o A B h j I F G H u y)) ∧
      ∀ F, BVList Q e o A B i F →
        ∀ C u y, BUClosed Q e o A B C →
        (BSxStep Q e o A B h j C F G H u y ↔
          BPtSeen Q e o A B h j F G u y ∧ BUFree Q e o A B C u) ∧
        (BSxKeep Q e o A B h j C F G H u y ↔ BPtSeen Q e o A B h j F G u y ∧ ¬ C u) ∧
        (BSxSmall Q e o A B h j C F G H u y →
          BSxKeep Q e o A B h j C F G H u y ∧ BOFades Q e o (BUCoeff Q e o A B h) l) ∧
        (BPtSeen Q e o A B h j F G u y → BUFree Q e o A B C u →
          (BOFades Q e o (BUCoeff Q e o A B h) l ↔ BSxSmall Q e o A B h j C F G H u y) ∧
          ∃ b, rc_count Q e o b ∧ ∀ m t, rc_count Q e o m → rc_count Q e o t →
          ∃ x a z, BSxPair Q e o A B h j C F G H u y x a ∧ IntrinsicSum Q a z o ∧
            ∀ c, rc_count Q e o c → ¬ SameRow Q c o → Within Q e o b c → Within Q e o c m →
              ∃ p v n d r, ¬ Within Q e o p t ∧
                BPtMark Q e o A B h (BVInsert Q F u y) H x a z c p v n d d ∧
                am_mul Q e o j d r ∧ Within Q e o p r)

theorem bsx_result (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BSxResult Q e o K L := by
  refine ⟨bpt_result w sol ee kc lc,?_,?_,?_⟩
  · exact fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ yz => bsx_self w yz
  · exact fun _ prime _ _ _ _ _ _ _ _ _ =>
      ⟨fun keep => bsx_exclude w prime keep,fun step => bsx_free w prime step⟩
  intro A B hA hB h mask nh
  obtain ⟨j,two,prime,_⟩ := ((bu_mask w hA hB).2 h mask).2.1
  refine ⟨j,two,prime,fun _ _ path _ hk nk => bsx_omit w hA hB mask nh path hk nk,
    fun _ _ next _ hk nk => bsx_transfer w two hA hB mask nh next hk nk,?_⟩
  intro i l hi il
  obtain ⟨G,path⟩ := bo_supply (F:=BUCoeff Q e o A B h) hi
  refine ⟨⟨G,_,path,bo_more path il⟩,?_⟩
  intro G H path next
  refine ⟨bsx_rank w two prime hA hB mask nh path il next,
    bsx_joint w two prime hA hB mask nh path il next,?_,?_⟩
  · exact fun _ _ pick ni => bsx_overlap w two prime hA hB mask nh path il next pick ni
  intro F list C u y old
  refine ⟨bsx_step w two prime hA hB mask nh path il next list old,
    bsx_keep w two prime hA hB mask nh path il next list old,
    fun test => bsx_force w prime hA hB mask nh next test,?_⟩
  intro seen free
  exact ⟨bsx_growth w two prime hA hB mask nh path il next list old seen free,
    bsx_sample w two prime hA hB mask nh path il next list old seen free⟩

/-- The locked input. Record the result only after constructing it. -/
theorem bsx_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BSxResult Q e o K L ∧ hs_member K L (BSxResult Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := bsx_result w sol ee kc lc
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BSxResult
#print axioms bsx_result
#print axioms bsx_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
