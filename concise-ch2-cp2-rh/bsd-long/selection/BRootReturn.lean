import BRootMark
import BRootPoint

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

/-- One selected cubic, one mask and the two marks.
    The exclusion of primes precedes the choice of reading G. -/
def BRootResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BLongResult Q e o K L ∧
  (∀ A B, Whole Q e o A → Whole Q e o B →
    ∀ h, BUMask Q e o A B h → ¬ SameRow Q h o →
    ∀ a, BUPoint Q e o A B a o →
      (∀ x, BUSpan Q e o A B (fun _ => False) a x ↔ SameRow Q x a) ∧
      ¬ BUFree Q e o A B (fun _ => False) a) ∧
  ∃ i n p B h x y a d t,
    Turn Q e o i ∧ IntrinsicSum Q e e n ∧ hs_cube Q e o n B ∧
    BSDCubic Q e o K L i p n B ∧ BUMask Q e o o B h ∧ ¬ SameRow Q h o ∧
    am_mul Q e o n n d ∧ IntrinsicSum Q x n t ∧ am_mul Q e o d t e ∧ IntrinsicSum Q n a o ∧
    BUPoint Q e o o B x y ∧ BUFree Q e o o B (fun _ => False) x ∧
    BUPoint Q e o o B a o ∧ ¬ BUFree Q e o o B (fun _ => False) a ∧
    BUIndependent Q e o o B e ∧ ¬ SameRow Q x a ∧
    (BVOutside Q e o (fun p =>
      ∃ b c u v, BARead Q e o o B p (BVInsert Q (fun _ _ => False) x y) b u ∧
        BARead Q e o o B p (BVInsert Q (fun _ _ => False) a o) c v ∧
        SameRow Q b c ∧ ¬ SameRow Q u v ∧
        (∀ N, BVTally Q e o o B p (BVInsert Q (fun _ _ => False) x y) N ↔
          BVTally Q e o o B p (BVInsert Q (fun _ _ => False) a o) N) ∧
        ∀ G, BLongAt Q e o o B (BVInsert Q (fun _ _ => False) x y) G p ↔
          BLongAt Q e o o B (BVInsert Q (fun _ _ => False) a o) G p)) ∧
    (∃ G, BORepeat Q e o (BUCoeff Q e o o B h) e G) ∧
    ∀ G, BORepeat Q e o (BUCoeff Q e o o B h) e G →
      BVOutside Q e o (BLongAt Q e o o B (BVInsert Q (fun _ _ => False) x y) G) ∧
      BVOutside Q e o (BLongAt Q e o o B (BVInsert Q (fun _ _ => False) a o) G) ∧
      ¬ (∀ u v, BUPoint Q e o o B u v →
        (BUFree Q e o o B (fun _ => False) u ↔
          BVOutside Q e o (BLongAt Q e o o B (BVInsert Q (fun _ _ => False) u v) G) ∧
          BOThin Q e o G))

theorem broot_result (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BRootResult Q e o K L := by
  refine ⟨blong_result w sol ee kc lc,fun _ _ hA hB _ mask nh _ =>
    broot_stop w hA hB mask nh,?_⟩
  have poles := bpo_result w kc lc
  obtain ⟨i,turn⟩ := poles.2.1
  obtain ⟨n,p,B,d,x,t,y,h,two,prime,_,_,_,cube,curve,nn,xn,dt,pt,_,free,first,mask,nh,_⟩ :=
    poles.2.2.1 i turn
  obtain ⟨a,na⟩ := (an_group w).reversible.onto n o
  have zero : Whole Q e o o := .inl (rc_null am_refl)
  have hB := bp_whole_cube w (.inl prime.1) cube
  have root := broot_point w prime.1 cube na
  have stop := (broot_stop w zero hB mask nh root).2
  have ne : ¬ SameRow Q x a := fun xa =>
    stop (bu_replace free (fun _ ok _ hit => ok.2.1 x a hit xa) (fun bad => bad))
  refine ⟨i,n,p,B,h,x,y,a,d,t,turn,two,cube,curve,mask,nh,nn,xn,dt,na,pt,free,root,stop,first,ne,
    broot_pair w zero hB pt root ne,bo_supply (count_one w),?_⟩
  intro G path
  exact ⟨broot_one w zero hB mask nh pt path,broot_one w zero hB mask nh root path,
    broot_each w zero hB mask nh pt free root path⟩

/-- The locked input. Record the result only after constructing it. -/
theorem broot_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BRootResult Q e o K L ∧ hs_member K L (BRootResult Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := broot_result w sol ee kc lc
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BRootResult
#print axioms broot_result
#print axioms broot_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
