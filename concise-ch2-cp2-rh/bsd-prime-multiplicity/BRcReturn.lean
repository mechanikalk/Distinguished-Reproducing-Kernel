import BRcBand
import BRcFixed
import BRcCorners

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

/-- A common bound precedes every choice of direction, product,
    depth or precision. Both test statements are equivalences. -/
def BRcResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BHwResult Q e o K L ∧
  ∀ A B, Whole Q e o A → Whole Q e o B →
    ∀ h, BUMask Q e o A B h → ¬ SameRow Q h o →
    ∃ d s t, rc_count Q e o d ∧ ¬ SameRow Q d o ∧ IntrinsicSum Q d e s ∧
      rc_count Q e o t ∧ ¬ SameRow Q t o ∧ BRcGap Q e o A B h d s t ∧
    (∀ q i C, IntrinsicSum Q e e q →
      (BUChain Q e o A B i C ↔ ∃ r, rc_count Q e o r ∧ ¬ SameRow Q r o ∧
        BRcGap Q e o A B h d s r ∧ BRcJoint Q e o A B h i r q C)) ∧
    ∀ t, rc_count Q e o t → ¬ SameRow Q t o → BRcGap Q e o A B h d s t →
    ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
      (∀ k r m, rc_count Q e o k → rc_count Q e o r → rc_count Q e o m →
        (∀ n z, rc_count Q e o n → Within Q e o n m → BOTotal Q e o G n z → BEBox Q e o k r n z) →
        ∀ j u, BRcProduct Q e o t j u →
        ∀ x y a b c H n z, rpow_at Q e o s j x → rpow_at Q e o d j y →
          am_mul Q e o x k a → am_mul Q e o y r b → am_mul Q e o u m c →
          BORepeat Q e o (BFsKeep Q o (CountDvd Q e o u) (BUCoeff Q e o A B h)) i H →
          rc_count Q e o n → Within Q e o n c → BOTotal Q e o H n z → BEBox Q e o a b n z) ∧
      (∀ k, rc_count Q e o k → ¬ SameRow Q k o →
        ∃ b, rc_count Q e o b ∧ ∀ m, rc_count Q e o m → ¬ SameRow Q m o → Within Q e o b m →
          (∃ j u x y v, BRcProduct Q e o t j u ∧ rpow_at Q e o d j x ∧ rpow_at Q e o s j y ∧
            am_mul Q e o x m v ∧ Within Q e o v y) ∧
          ∀ j u x y v c H n z, BRcProduct Q e o t j u →
            rpow_at Q e o d j x → rpow_at Q e o s j y → am_mul Q e o x m v → Within Q e o v y →
            am_mul Q e o u m c →
            BORepeat Q e o (BFsKeep Q o (CountDvd Q e o u) (BUCoeff Q e o A B h)) i H →
            rc_count Q e o n → Within Q e o n c → BOTotal Q e o H n z → BEBox Q e o k e n z) ∧
      (∀ k, rc_count Q e o k → ¬ SameRow Q k o →
        ∃ b, rc_count Q e o b ∧ ∀ m, rc_count Q e o m → ¬ SameRow Q m o → Within Q e o b m →
          ∀ p j u v c H n z, CountPrime Q e o p → ¬ CountDvd Q e o p t →
            rpow_at Q e o p j u → am_mul Q e o d m v → Within Q e o v j → am_mul Q e o u m c →
            BORepeat Q e o (BFsKeep Q o (CountDvd Q e o u) (BUCoeff Q e o A B h)) i H →
            rc_count Q e o n → Within Q e o n c → BOTotal Q e o H n z → BEBox Q e o k e n z) ∧
      (∀ j u, BRcProduct Q e o t j u → ¬ SameRow Q j o →
        (BOFades Q e o (BUCoeff Q e o A B h) i ↔
          BOFades Q e o (BFsKeep Q o (fun v => ¬ CountDvd Q e o u v) (BUCoeff Q e o A B h)) i)) ∧
      (BOFades Q e o (BUCoeff Q e o A B h) i ↔ BRcSome Q e o A B h i t) ∧
      (BOFades Q e o (BUCoeff Q e o A B h) i →
        ∀ k, rc_count Q e o k → ¬ SameRow Q k o →
          ∃ b c, rc_count Q e o b ∧ rc_count Q e o c ∧
            ∀ j u n, BRcProduct Q e o t j u → ¬ SameRow Q j o →
              rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n → (BRcWindow Q e o c u n ∨ Within Q e o c j) →
              (∀ H z, BORepeat Q e o (BFsKeep Q o (CountDvd Q e o u) (BUCoeff Q e o A B h)) i H →
                BOTotal Q e o H n z → BEBox Q e o k e n z) ∧
              ∀ I y, BORepeat Q e o (BFsKeep Q o (fun v => ¬ CountDvd Q e o u v) (BUCoeff Q e o A B h)) i I →
                BOTotal Q e o I n y → BEBox Q e o k e n y)

theorem brc_result (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BRcResult Q e o K L := by
  refine ⟨bhw_result w sol ee kc lc,?_⟩
  intro A B hA hB h mask nh
  obtain ⟨d,s,t,hd,nd,ds,ht,nt,gap⟩ := brc_gap w hA hB mask nh
  refine ⟨d,s,t,hd,nd,ds,ht,nt,gap,
    fun _ _ _ two => brc_corners w hA hB mask nh ht nt gap two,?_⟩
  intro t ht nt gap i G path
  have hh := ((bu_mask w hA hB).2 h mask).1
  have fade := bfs_thin w (bu_reading w hA hB mask).1 path
  exact ⟨fun _ _ _ hk hr hm early _ _ prod => brc_scale w hA hB hh hd nd ds gap path hk hr hm early prod,
    fun _ hk nk => brc_band w hA hB mask nh hd nd ds ht nt gap path hk nk,
    fun _ hk nk => brc_single w hA hB mask nh hd nd ds gap path hk nk,
    fun _ _ prod nj => brc_fixed w hA hB hh hd nd ds gap path prod nj,
    fade.trans (brc_recover w hA hB hh hd nd ds gap path ht nt),
    fun hit _ hk nk => brc_forward w hA hB hh hd nd ds gap path (fade.mp hit) hk nk⟩

/-- The locked input. Record the result only after constructing it. -/
theorem brc_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BRcResult Q e o K L ∧ hs_member K L (BRcResult Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := brc_result w sol ee kc lc
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BRcResult
#print axioms brc_result
#print axioms brc_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
