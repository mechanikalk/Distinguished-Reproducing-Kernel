import BMkCompare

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

/-- On every equation in the family A = k(4k + 1), B = 0,
    exhibit a free mark and a dependent mark for the same first pass. -/
def BMkResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BPoResult Q e o K L ∧
  ∃ n q, IntrinsicSum Q e e n ∧ CountPrime Q e o n ∧ am_mul Q e o n n q ∧
  ∀ k, rc_count Q e o k → ¬ SameRow Q k o →
    ∃ l v A s t x y h,
      am_mul Q e o q k l ∧ IntrinsicSum Q l e v ∧ am_mul Q e o k v A ∧
      Whole Q e o A ∧ BUMask Q e o A o h ∧ ¬ SameRow Q h o ∧
      am_mul Q e o n s e ∧ IntrinsicSum Q l s t ∧ am_mul Q e o q x e ∧ am_mul Q e o t x y ∧
      BUPoint Q e o A o o o ∧ BUPoint Q e o A o x y ∧ BPoAt Q e o n n x ∧
      ¬ BUFree Q e o A o (fun _ => False) o ∧ BUFree Q e o A o (fun _ => False) x ∧
      (∀ j C, ¬ BVPick Q e o A o j C (BVOne Q o)) ∧
      BVPick Q e o A o e (BUSpan Q e o A o (fun _ => False) x)
        (BVInsert Q (fun _ _ => False) x y) ∧
      BUIndependent Q e o A o e ∧
      (∀ j G, BORepeat Q e o (BUCoeff Q e o A o h) j G →
        (BVFit Q e o A o (BVOne Q o) G ↔ SameRow Q e j) ∧
        (BVFit Q e o A o (BVInsert Q (fun _ _ => False) x y) G ↔ SameRow Q e j)) ∧
      ∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p h →
        ∃ m i j c u a b r z d, am_mul Q e o p p m ∧
          BVCell Q e o p o o i ∧ BVCell Q e o p x y j ∧ ¬ SameRow Q i j ∧
          CountRead Q e o (BVLeft Q e o A o p (fun _ _ => False)) m c u ∧
          CountRead Q e o (BVLeft Q e o A o p (BVOne Q o)) m a r ∧
          CountRead Q e o (BVLeft Q e o A o p (BVInsert Q (fun _ _ => False) x y)) m b z ∧
          IntrinsicSum Q a e c ∧ IntrinsicSum Q b e c ∧ SameRow Q a b ∧
          IntrinsicSum Q r i u ∧ IntrinsicSum Q z j u ∧ ¬ SameRow Q r z ∧
          BODiv Q e o (BUCoeff Q e o A o h) p d ∧ IntrinsicSum Q a d p ∧ IntrinsicSum Q b d p

theorem bmk_result (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BMkResult Q e o K L := by
  have old := bpo_result w kc lc
  have one := count_one w
  have zero : Whole Q e o o := .inl (rc_null am_refl)
  obtain ⟨n,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have oe := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  have prime : CountPrime Q e o n :=
    ⟨rc_succ one two,ri_two_live w two,fun ne => am_one_live w (rc_injective w two oe ne),
      fun _ _ ha hb => factor_two w ha hb two⟩
  obtain ⟨q,hq,nn⟩ := cd_mul w prime.1 prime.1
  refine ⟨old,n,q,two,prime,nn,?_⟩
  intro k hk nk
  obtain ⟨l,hl,qk⟩ := cd_mul w hq hk
  obtain ⟨v,le⟩ := (an_group w).reversible.toProbeSum.total l e
  obtain ⟨A,hA,kv⟩ := cd_mul w hk (rc_succ hl le)
  have ha : Whole Q e o A := .inl hA
  have na := aq_live w kv nk (roc_live w hl le)
  obtain ⟨⟨h,mask,nh⟩,origin,_,stuck⟩ := bu_example w ha na
  obtain ⟨s,t,x,y,ns,ls,qx,tx,pt,pole⟩ := bmk_point w two prime nn hk qk le kv
  have free := bpo_free w two prime ha zero (.inl prime.1)
    ⟨e,.inl one,am_one_right w (cd_axis w prime.1)⟩ (x:=x) ⟨⟨y,pt⟩,pole⟩
  have pick : BVPick Q e o A o e (BUSpan Q e o A o (fun _ => False) x)
      (BVInsert Q (fun _ _ => False) x y) :=
    fun _ start step => step o e _ _ x y (start o am_refl) oe pt free
  have hit := bv_forget w pick
  obtain ⟨list,no,_⟩ := bv_example w ha na
  exact ⟨l,v,A,s,t,x,y,h,qk,le,kv,ha,mask,nh,ns,ls,qx,tx,origin,pt,pole,stuck,free,
    no,pick,⟨_,hit.1⟩,fun _ _ path => ⟨bv_fit w ha zero mask nh list path,
    bv_fit w ha zero mask nh hit.2.1 path⟩,
    bmk_compare w two prime.1 nn hl ns ls qx tx ha mask pt⟩

/-- The locked input. Record the result only after constructing it. -/
theorem bmk_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BMkResult Q e o K L ∧ hs_member K L (BMkResult Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := bmk_result w kc lc
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BMkResult
#print axioms bmk_result
#print axioms bmk_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
