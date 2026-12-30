import BHwRigid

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

/-- The same removed cells occur with multiplier G(k) across the
    coprime product. This includes its sign and all its cancellations. -/
theorem bhw_cross (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (prime : CountPrime Q e o d)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hp : CountPrime Q e o p) (hk : rc_count Q e o k)
    (miss : ¬ CountDvd Q e o p k) (pk : am_mul Q e o p k q)
    (cut : BHwCut Q e o A B h d i G p z) (loss : BHwLoss Q e o A B h d p l)
    (ky : G k y) (qv : G q v) (ly : am_mul Q e o l y u) (zy : am_mul Q e o z y t) :
    IntrinsicSum Q v u t := by
  have src := (bo_layer w (bu_reading w hA hB mask).1 path).2
  obtain ⟨x,px⟩ := src.1 p hp.1 hp.2.1
  have sum := (bhw_cut w hA hB mask nh prime path hp.1 hp.2.1 px loss).mp cut
  have fac := bsp_factor w hA hB ((bu_mask w hA hB).2 h mask).1 path
  have xy := fac p e p k q x y v hp (rpow_one w (cd_axis w hp.1)) hk miss pk px ky qv
  exact ad_right w (an_group w) sum xy ly zy

/-- A single failed product detects the first direction. Both cofactor
    entries are identical in the two readings. Keeping those entries
    rules out treating a changed prime as another admissible value. -/
theorem bhw_product (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (two : IntrinsicSum Q e e d) (prime : CountPrime Q e o d)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
    BUIndependent Q e o A B e ↔
      ∃ p k q z y v, CountPrime Q e o p ∧ rc_count Q e o k ∧
        ¬ CountDvd Q e o p k ∧ am_mul Q e o p k q ∧
        BHwCut Q e o A B h d i G p z ∧
        G k y ∧ BHwCut Q e o A B h d i G k y ∧
        G q v ∧ BHwCut Q e o A B h d i G q v ∧ ¬ am_mul Q e o z y v := by
  have src := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have dst := (bhw_rows w hA hB mask nh prime path).1
  have data := bhw_data w hA hB mask nh prime
  constructor
  · intro ind
    obtain ⟨t,ht,nt,_,all⟩ := bhw_many w hA hB mask nh two prime ind (count_one w)
    obtain ⟨p,hp,pt,_⟩ := bce_prime w ht nt (count_one w)
    obtain ⟨l,loss⟩ := data.1 p hp.1 hp.2.1
    have nl : ¬ SameRow Q l o := fun lo => read_no_back w
      (show Smaller Q e o o e from ⟨e,count_one w,am_one_live w,
        an_swap w ((rc_add_zero w am_refl).mpr am_refl)⟩)
      (within_trans w (all p l ⟨hp,pt⟩ loss) ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr lo⟩)
    obtain ⟨a,b,k,y,ha,na,ae,hb,nb,be,ab,miss,ky,ny⟩ := bpg_witness w hA hB mask nh path hp
    have hk := count_mul w ha hb ab
    have nk := aq_live w ab na nb
    have ke : ¬ SameRow Q k e := fun eq => ae (factor_one w ha hb (am_move w ab am_refl am_refl eq)).1
    obtain ⟨q,hq,pk⟩ := cd_mul w hp.1 hk
    obtain ⟨v,qv⟩ := src.1 q hq (aq_live w pk hp.2.1 nk)
    obtain ⟨z,cut⟩ := dst.1 p hp.1 hp.2.1
    refine ⟨p,k,q,z,y,v,hp,hk,miss,pk,cut,ky,.inr ⟨?_,y,ky,am_refl⟩,
      qv,.inr ⟨?_,v,qv,am_refl⟩,?_⟩
    · exact fun hit => (hit.1.1.2.2.2 a b ha hb ab).elim ae be
    · exact fun hit => (hit.1.1.2.2.2 p k hp.1 hk pk).elim hp.2.2.1 ke
    intro zy
    obtain ⟨u,ly,_⟩ := am_total w (cd_axis w (bhw_count loss)) y
    have vu := bhw_cross w hA hB mask nh prime path hp hk miss pk cut loss ky qv ly zy
    exact aq_live w ly nl ny ((an_group w).cancel vu ((rc_add_zero w am_refl).mpr am_refl) am_refl)
  rintro ⟨p,k,q,z,y,v,hp,hk,miss,pk,cut,ky,_,qv,_,bad⟩
  obtain ⟨x,px⟩ := src.1 p hp.1 hp.2.1
  obtain ⟨l,loss⟩ := data.1 p hp.1 hp.2.1
  refine bhw_first w hA hB two prime loss ?_
  intro lo
  have xz := (rc_add_zero w lo).mp ((bhw_cut w hA hB mask nh prime path hp.1 hp.2.1 px loss).mp cut)
  have fac := bsp_factor w hA hB ((bu_mask w hA hB).2 h mask).1 path
  exact bad (am_move w (fac p e p k q x y v hp (rpow_one w (cd_axis w hp.1))
    hk miss pk px ky qv) xz am_refl am_refl)

#print axioms bhw_cross
#print axioms bhw_product
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
