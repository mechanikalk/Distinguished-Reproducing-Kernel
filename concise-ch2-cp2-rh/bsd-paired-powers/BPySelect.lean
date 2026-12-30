import BPyBand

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

/-- Keep every previously imposed condition outside the finite exception.
    The prime can also avoid the supplied count t. -/
theorem bpy_select (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (axis : SameRow Q A o ∨ SameRow Q B o) (two : IntrinsicSum Q e e r)
    (hJ : rc_count Q e o J) (rJ : Within Q e o r J)
    {U' : X → Prop} (good : BVOutside Q e o U')
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) :
    ∃ p, CountPrime Q e o p ∧ ¬ CountDvd Q e o p t ∧ ¬ CountDvd Q e o p h ∧
      BUCoeff Q e o A B h p o ∧ U' p ∧ BPyBand Q e o (BUCoeff Q e o A B h) J p := by
  obtain ⟨_,⟨r',two',hr,cut⟩,_⟩ := (bu_mask w hA hB).2 h mask
  obtain ⟨b,hb,rb⟩ := rJ
  have rJ' : Within Q e o r' J :=
    ⟨b,hb,(ag_rows w ((an_group w).single two two') am_refl am_refl).mp rb⟩
  obtain ⟨q,hq,ii⟩ := cd_mul w hJ hJ
  obtain ⟨v,qq⟩ := (an_group w).reversible.toProbeSum.total q q
  have hv := count_add w hq hq qq
  obtain ⟨l,hl,nl,cover⟩ := count_common_multiple w hv
  obtain ⟨p,hp,pt,ph,blank,⟨hit,miss⟩,_⟩ :=
    bcl_select w hA hB mask nh axis _ (bv_join w good (bv_keep hl nl)) t ht nt
  obtain ⟨c,hc,_,vc⟩ := (bds_bound w (.inl hp.1) hv).resolve_right
    (fun small => miss (cover p hp.1 hp.2.1 small))
  exact ⟨p,hp,pt,ph,blank,hit,
    bpy_band w hA hB mask nh hp ph blank two' hr cut hJ rJ' ii ⟨v,hv,qq,c,hc,vc⟩⟩

#print axioms bpy_select
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
