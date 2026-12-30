import BPyJoint
import BPyOmit
import BPyTail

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

/-- At one retained prime a run that tests the nested spans on the
    successive signed readings is sufficient, even without the final grid. -/
theorem bpy_rank (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o) :
    BUIndependent Q e o A B i ↔
      ∃ p C F G, CountPrime Q e o p ∧ ¬ CountDvd Q e o p h ∧ BPySteps Q e o A B h p i C F G := by
  constructor
  · rintro ⟨C,chain⟩
    obtain ⟨F,pick⟩ := bv_pick chain
    obtain ⟨G,_,steps⟩ := bpy_steps w hA hB mask nh pick
    obtain ⟨p,_,hp,_,ph,run⟩ := bv_witness w
      (bv_join w (bv_keep ((bu_mask w hA hB).2 h mask).1 nh) steps)
    exact ⟨p,C,F,G,hp,ph,run⟩
  rintro ⟨_,C,_,_,_,_,run⟩
  exact ⟨C,(bv_forget w (bpy_chain w hA hB mask nh run).1).1⟩

/-- The paired readings at all exponents, the effect of one omission,
    and the joint tests for each prescribed selection. -/
def BPyResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BClResult Q e o K L ∧ ∃ f,
  ∀ A B, Whole Q e o A → Whole Q e o B →
    ∀ h, BUMask Q e o A B h → ¬ SameRow Q h o →
    (∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
      BVOutside Q e o (fun p =>
        (∀ k a x, rpow_at Q e o p k a → G a x → rc_count Q e o x) →
        ∀ k a x, rpow_at Q e o p k a → G a x → rc_count Q e o x ∧ ¬ SameRow Q x o) ∧
      (BOThin Q e o G →
        ¬ BVOutside Q e o (fun p => ∀ k a x, rpow_at Q e o p k a → G a x → rc_count Q e o x))) ∧
    (∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p h →
      ∀ d, am_mul Q e o p p d →
      ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
      (∀ v, BUCoeff Q e o A B h p v →
        ∀ r l, CountPrime Q e o r → CountDvd Q e o r h → am_mul Q e o r r l →
        ∀ k a b c t m x u y z, rpow_at Q e o p k a → rpow_at Q e o r k b →
          am_mul Q e o d a c → am_mul Q e o l b t → am_mul Q e o p a m →
          G a x → G m u → G c y → G t z → BEEq Q e o p v y u x z) ∧
      ∀ g, am_mul Q e o p h g →
        ∃ I, BORepeat Q e o (BUCoeff Q e o A B g) i I ∧
          (BOFades Q e o (BUCoeff Q e o A B h) i ↔ BOThin Q e o I) ∧ ¬ BClFlip Q e o I d) ∧
    (∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p h → BUCoeff Q e o A B h p o →
      ∀ r, IntrinsicSum Q e e r → CountPrime Q e o r → CountDvd Q e o r h →
      ∀ J q, rc_count Q e o J → Within Q e o r J → am_mul Q e o J J q →
        (∃ t, rc_count Q e o t ∧ IntrinsicSum Q q q t ∧ Within Q e o t p) →
        BPyBand Q e o (BUCoeff Q e o A B h) J p) ∧
    ((SameRow Q A o ∨ SameRow Q B o) → ∀ r J, IntrinsicSum Q e e r →
      rc_count Q e o J → Within Q e o r J → ∀ U, BVOutside Q e o U →
      ∀ t, rc_count Q e o t → ¬ SameRow Q t o →
        ∃ p, CountPrime Q e o p ∧ ¬ CountDvd Q e o p t ∧ ¬ CountDvd Q e o p h ∧
          BUCoeff Q e o A B h p o ∧ U p ∧ BPyBand Q e o (BUCoeff Q e o A B h) J p) ∧
    ∀ i, (BUIndependent Q e o A B i ↔
      ∃ p C F G, CountPrime Q e o p ∧ ¬ CountDvd Q e o p h ∧ BPySteps Q e o A B h p i C F G) ∧
    ∀ C F, BVPick Q e o A B i C F ↔
    ∃ G, BORepeat Q e o (BUCoeff Q e o A B h) i G ∧
      BVOutside Q e o (fun p => ¬ CountDvd Q e o p h ∧
        (∃ t s, BGdPins Q e o f K L A B p t s) ∧
        BGdTest Q e o f K L A B p (BOTotal Q e o G) C F ∧ BPySteps Q e o A B h p i C F G) ∧
      ((SameRow Q A o ∨ SameRow Q B o) →
        ∃ J r, IntrinsicSum Q e e r ∧ IntrinsicSum Q i r J ∧ rc_count Q e o J ∧
          ∀ t, rc_count Q e o t → ¬ SameRow Q t o →
          ∃ p, CountPrime Q e o p ∧ ¬ CountDvd Q e o p t ∧ ¬ CountDvd Q e o p h ∧
            BUCoeff Q e o A B h p o ∧ (∃ u v, BGdPins Q e o f K L A B p u v) ∧
            BGdTest Q e o f K L A B p (BOTotal Q e o G) C F ∧
            BPySteps Q e o A B h p i C F G ∧ BPyBand Q e o (BUCoeff Q e o A B h) J p)

theorem bpy_result (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BPyResult Q e o K L := by
  refine ⟨bcl_result w sol ee kc lc,f,?_⟩
  intro A B hA hB h mask nh
  refine ⟨fun _ _ path => ⟨bpy_tail w hA hB mask nh path,bpy_active w hA hB mask nh path⟩,
    ?_,?_,?_,fun _ => ⟨bpy_rank w hA hB mask nh,fun _ _ =>
    bpy_joint w sol ee kc lc hA hB mask nh⟩⟩
  · intro p hp keep d pp i G path
    exact ⟨fun _ pv _ _ hr cut rr _ _ _ _ _ _ _ _ _ _ =>
      bpy_full w hA hB mask hp keep pv hr cut pp rr path,
      fun _ ph => bpy_omit w hA hB mask hp keep pp ph path⟩
  · exact fun _ hp keep blank _ two hr cut _ _ =>
      bpy_band w hA hB mask nh hp keep blank two hr cut
  exact fun axis _ _ two hJ rJ _ good _ =>
    bpy_select w hA hB mask nh axis two hJ rJ good

/-- The locked input. Record the result only after constructing it. -/
theorem bpy_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BPyResult Q e o K L ∧ hs_member K L (BPyResult Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := bpy_result w sol ee kc lc
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms bpy_rank
#print axioms BPyResult
#print axioms bpy_result
#print axioms bpy_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
