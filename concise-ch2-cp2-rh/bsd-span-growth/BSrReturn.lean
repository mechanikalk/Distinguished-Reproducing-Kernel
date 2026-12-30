import BSrSingle
import BSrThree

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

/-- The period is fixed before the equation. The same scan fixes the
    number retained at each step. The initial rate is supplied once
    for the equation, before any span or pass is chosen. -/
def BSrResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BSqResult Q e o K L ∧
  (∃ m t, IntrinsicSum Q e e m ∧ IntrinsicSum Q m e t ∧
    ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →
    ∀ l G, BORepeat Q e o (BUCoeff Q e o A B h) l G → ∀ j, IntrinsicSum Q l e j →
    ((∃ i C p q c, BSrMeasure Q e o A B t m e e i C p q c ∧
      BGeRead Q e o (BFsInside Q e o t) G p q) ↔ BUIndependent Q e o A B j) ∧
    ∃ v u c, rpow_at Q e o t l v ∧ rpow_at Q e o m l u ∧ IntrinsicSum Q v c o ∧
      BGeRead Q e o (BFsInside Q e o t) G v u ∧
      (BOFades Q e o (BUCoeff Q e o A B h) j ↔
        BGeRead Q e o (fun n => ¬ BFsInside Q e o t n) G c u)) ∧
  ∀ k t, rc_count Q e o k → ¬ SameRow Q k o → ¬ SameRow Q k e → IntrinsicSum Q k e t →
  ∃ m, BOScan Q e o (BSpRough Q e o t (BAOnes Q e)) o t m ∧
    rc_count Q e o m ∧ ¬ SameRow Q m o ∧ Smaller Q e o m t ∧
  ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →
  ∃ a b, rc_count Q e o a ∧ ¬ SameRow Q a o ∧ rc_count Q e o b ∧ ¬ SameRow Q b o ∧
    BGeRead Q e o (BFsInside Q e o t) (BUCoeff Q e o A B h) a b ∧
    (∀ i C, BUChain Q e o A B i C ↔ ∃ p q c, BSrMeasure Q e o A B t m a b i C p q c) ∧
    ∀ l G, BORepeat Q e o (BUCoeff Q e o A B h) l G → ∀ j, IntrinsicSum Q l e j →
    (∀ C z, BUClosed Q e o A B C → BULive Q e o A B z → BUFree Q e o A B C z →
      ∃ s r T U x y v u p q, BCuList Q e o A B s T ∧ BCuList Q e o A B r U ∧
        (∀ d g, U d g → T d g) ∧ BSrGrid Q e o A B T U x y ∧
        (∀ d g, T d g → BSrPoles Q e o A B t d ∧ BUSpan Q e o A B C z d ∧
          BUFree Q e o A B C d ∧ ¬ BUFree Q e o A B (BUSpan Q e o A B C z) d) ∧
        rpow_at Q e o t j x ∧ rpow_at Q e o m j y ∧
        am_mul Q e o x a v ∧ am_mul Q e o y b u ∧ am_mul Q e o m v p ∧ am_mul Q e o t u q ∧
        BGeRead Q e o (BFsInside Q e o t) G p q) ∧
    (∀ i C p q c, BSrMeasure Q e o A B t m a b i C p q c →
      (BGeRead Q e o (BFsInside Q e o t) G p q ↔ SameRow Q i j) ∧
      (BGeRead Q e o (BFsInside Q e o t) G p q ∧
        BGeRead Q e o (fun n => ¬ BFsInside Q e o t n) G c q ↔
          SameRow Q i j ∧ BOFades Q e o (BUCoeff Q e o A B h) j)) ∧
    ((∃ i C p q c, BSrMeasure Q e o A B t m a b i C p q c ∧
      BGeRead Q e o (BFsInside Q e o t) G p q) ↔ BUIndependent Q e o A B j) ∧
    ((∃ i C p q c, BSrMeasure Q e o A B t m a b i C p q c ∧
      BGeRead Q e o (BFsInside Q e o t) G p q ∧
      BGeRead Q e o (fun n => ¬ BFsInside Q e o t n) G c q) ↔
        BUIndependent Q e o A B j ∧ BOFades Q e o (BUCoeff Q e o A B h) j)

theorem bsr_result (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BSrResult Q e o K L := by
  have old := bsq_result w sol ee kc lc
  refine ⟨old,?_,?_⟩
  · obtain ⟨_,m,_,two,prime,_⟩ := old.2
    obtain ⟨t,mt⟩ := (an_group w).reversible.toProbeSum.total m e
    exact ⟨m,t,two,mt,fun _ _ _ hA hB mask nh _ _ path _ lj =>
      bsr_fixed w hA hB mask nh two prime mt path lj⟩
  intro k t hk nk ke kt
  obtain ⟨m,scan,hm,nm,lt⟩ := bsr_period w hk nk kt
  refine ⟨m,scan,hm,nm,lt,?_⟩
  intro A B h hA hB mask nh
  have ht := rc_succ hk kt
  have nt := roc_live w hk kt
  obtain ⟨a,b,_,_,ha,na,hb,nb,_,_,rate,_⟩ :=
    bge_supply w hA hB mask (bo_begin am_refl) ht nt scan
  refine ⟨a,b,ha,na,hb,nb,rate,?_,?_⟩
  · intro i C
    obtain ⟨d,hd,_,md⟩ := lt
    refine ⟨bsr_measure w hA hB mask nh hk nk ke kt hm nm ⟨d,hd,md⟩ ha hb,?_⟩
    rintro ⟨_,_,_,_,_,_,_,_,_,_,_,walk,grid,_⟩
    exact (bsr_read w hA hB ht hm walk grid).1
  intro l G path j lj
  exact ⟨bsr_flat w hA hB mask nh ht nt scan lt ha na hb nb rate path lj,
    fun _ _ _ _ _ measure =>
    (bsr_decide w hA hB mask ht nt scan lt ha na hb nb rate measure path lj).2,
    bsr_match w hA hB mask nh hk nk ke kt scan lt ha na hb nb rate path lj⟩

/-- The locked input. Record the result only after constructing it. -/
theorem bsr_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BSrResult Q e o K L ∧ hs_member K L (BSrResult Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := bsr_result w sol ee kc lc
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BSrResult
#print axioms bsr_result
#print axioms bsr_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
