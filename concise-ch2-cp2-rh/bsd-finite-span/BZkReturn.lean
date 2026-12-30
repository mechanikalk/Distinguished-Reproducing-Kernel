import BZkRank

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

/-- A fixed equation, one layer G and its immediate successor. Every
    recovery and every failure of recovery uses those same readings.
    The last equivalence gives a conjunction, leaving BUBSD open. -/
def BZkResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BXdResult Q e o K L ∧
  ∃ m, BGbEight Q e m ∧
  ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →
  ∀ i, rc_count Q e o i →
    (∃ G j, BORepeat Q e o (BUCoeff Q e o A B h) i G ∧ IntrinsicSum Q i e j) ∧
    ∀ G j, BORepeat Q e o (BUCoeff Q e o A B h) i G → IntrinsicSum Q i e j →
    (∀ r p g q v n, rc_count Q e o r → Box Q e o A r → Box Q e o B r →
      CountPrime Q e o p → BCeWide Q e o r p → rc_count Q e o g → IntrinsicSum Q g e p →
      rpow_at Q e o g i q → rpow_at Q e o p j v → rc_count Q e o n → ¬ SameRow Q n o →
      ∀ C z, BZkRead Q e o r C (BZkMark Q e o A B m q v p n G) z ↔
        BZkRead Q e o r C (BUPoint Q e o A B) z ∧ BSqFace Q e o A B m q v p n G) ∧
    (∀ C z, BZkNow Q e o A B h i G C z →
      ∃ r, rc_count Q e o r ∧ Box Q e o A r ∧ Box Q e o B r ∧
        ∀ s p, rc_count Q e o s → Within Q e o r s →
          CountPrime Q e o p → ¬ CountDvd Q e o p h → BCeWide Q e o s p →
          ∀ l I, BORepeat Q e o (BUCoeff Q e o A B h) l I →
            BZkRead Q e o s C (fun x y => BCeFit Q e o A B p l e
              (BVInsert Q (fun _ _ => False) x y) (BOTotal Q e o I)) z) ∧
    (∀ C z, BZkTail Q e o A B h i j m G C z ↔
      BZkNow Q e o A B h i G C z ∧ BOFades Q e o (BUCoeff Q e o A B h) j) ∧
    ∀ k, ((∃ C, BZkChain Q e o (BZkNow Q e o A B h i G) k C) ↔ BUIndependent Q e o A B k) ∧
      (¬ SameRow Q k o → ∀ C, BZkChain Q e o (BZkTail Q e o A B h i j m G) k C ↔
        BZkChain Q e o (BZkNow Q e o A B h i G) k C ∧ BOFades Q e o (BUCoeff Q e o A B h) j) ∧
      (¬ SameRow Q k o → ((∃ C, BZkChain Q e o (BZkTail Q e o A B h i j m G) k C) ↔
        BUIndependent Q e o A B k ∧ BOFades Q e o (BUCoeff Q e o A B h) j))

theorem bzk_result (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BZkResult Q e o K L := by
  obtain ⟨m,eight⟩ := bgb_eight w
  refine ⟨bxd_result w sol ee kc lc,m,eight,?_⟩
  intro A B h hA hB mask nh i hi
  obtain ⟨G,path⟩ := (bu_reading w hA hB mask).2.2.1 i hi
  obtain ⟨j,ij⟩ := (an_group w).reversible.toProbeSum.total i e
  refine ⟨⟨G,j,path,ij⟩,?_⟩
  intro I l other il
  refine ⟨?_,fun _ _ now => bzk_fixed w mask ((bzk_now w mask nh other).mp now),
    fun _ _ => bzk_tail w hA hB mask nh other il eight,?_⟩
  · intro r p g q v n hr ar br hp wide hf fe fy pv hn nn C z
    exact bzk_face w hr ar br mask other il eight hp wide hf fe fy pv hn nn
  intro k
  have rank := bzk_rank (k:=k) w hA hB mask nh other il eight
  exact ⟨rank.1,fun nk _ => bzk_chain w hA hB mask nh other il eight nk,rank.2⟩

/-- The locked input. Record the result only after constructing it. -/
theorem bzk_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BZkResult Q e o K L ∧ hs_member K L (BZkResult Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := bzk_result w sol ee kc lc
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BZkResult
#print axioms bzk_result
#print axioms bzk_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
