import BMkRead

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

/-- The very same grid before and after either deletion. No additional
    primes are omitted. The index sum separates what the count merges. -/
theorem bmk_compare (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (hn : rc_count Q e o n)
    (nn : am_mul Q e o n n q) (hl : rc_count Q e o l)
    (ns : am_mul Q e o n s e) (ls : IntrinsicSum Q l s t)
    (qx : am_mul Q e o q x e) (tx : am_mul Q e o t x y)
    (hA : Whole Q e o A) (mask : BUMask Q e o A o h) (pt : BUPoint Q e o A o x y) :
    ∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p h →
      ∃ m i j c u a b r z d, am_mul Q e o p p m ∧
        BVCell Q e o p o o i ∧ BVCell Q e o p x y j ∧ ¬ SameRow Q i j ∧
        CountRead Q e o (BVLeft Q e o A o p (fun _ _ => False)) m c u ∧
        CountRead Q e o (BVLeft Q e o A o p (BVOne Q o)) m a r ∧
        CountRead Q e o (BVLeft Q e o A o p (BVInsert Q (fun _ _ => False) x y)) m b z ∧
        IntrinsicSum Q a e c ∧ IntrinsicSum Q b e c ∧ SameRow Q a b ∧
        IntrinsicSum Q r i u ∧ IntrinsicSum Q z j u ∧ ¬ SameRow Q r z ∧
        BODiv Q e o (BUCoeff Q e o A o h) p d ∧ IntrinsicSum Q a d p ∧ IntrinsicSum Q b d p := by
  intro p hp keep
  have zero : Whole Q e o o := .inl (rc_null am_refl)
  obtain ⟨N,grid,_⟩ := bu_count w hA zero hp
  obtain ⟨m,c,u,pp,read,cn⟩ := bv_first grid
  obtain ⟨i,j,first,last,ij,hi,ni,im,hj,nj,jm⟩ :=
    bmk_cells w two hn nn hl ns ls qx tx hA mask hp keep pp
  obtain ⟨a,r,left,ac,ri⟩ := bmk_take w hA hp pp read (bu_origin w hA) first hi ni im
  obtain ⟨b,z,right,bc,zj⟩ := bmk_take w hA hp pp read pt last hj nj jm
  obtain ⟨d,pd⟩ := (bo_repeat_data w (bu_reading w hA zero mask).1).1 p hp.1 hp.2.1
  have ab := rc_injective w ac bc am_refl
  have ad := bmk_count w hA mask hp keep grid ac cn pd
  exact ⟨m,i,j,c,u,a,b,r,z,d,pp,first,last,ij,read,left,right,ac,bc,ab,ri,zj,
    fun rz => ij ((an_group w).cancel ((ag_rows w rz am_refl am_refl).mp ri) zj am_refl),
    pd,ad,(ag_rows w ab am_refl am_refl).mp ad⟩

#print axioms bmk_compare
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
