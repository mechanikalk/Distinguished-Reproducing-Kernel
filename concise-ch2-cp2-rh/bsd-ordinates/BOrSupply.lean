import BOrPrime
import BOrLift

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

/-- Every count c occurs as a hit ordinate at a retained prime
    past any prescribed bound d. -/
theorem bor_supply (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o) :
    ∀ c d, rc_count Q e o c →
      rc_count Q e o d → ∃ p t n a, CountPrime Q e o p ∧ ¬ CountDvd Q e o p h ∧
        ¬ Within Q e o p d ∧ BQCell Q e o p t a c ∧ IntrinsicSum Q n e t ∧
        CountDivision Q e o p n c a ∧ BUHit Q e o A B p t ∧ Smaller Q e o c p := by
  intro c d hc hd
  have hh := ((bu_mask w hA hB).2 h mask).1
  obtain ⟨b,hb,nb,late⟩ := bor_rise w hA
  obtain ⟨r,hr,first⟩ := bb_middle_after w hb hh
  obtain ⟨s,hs,last⟩ := bb_middle_after w hc hd
  obtain ⟨m,hm,both⟩ := bb_middle_after w hr hs
  obtain ⟨rm,sm,_⟩ := both m (bo_inside w)
  obtain ⟨bm,hm',_⟩ := first m rm
  obtain ⟨cm,dm,_⟩ := last m sm
  obtain ⟨l,hl,nl,cover⟩ := count_common_multiple w hm
  have bl := divisor_within w hb nl (cover b hb nb bm)
  obtain ⟨p,x,z,hp,pl,hx,err,null⟩ :=
    bor_offset w hA hB hc hl nl (fun y ly => late y (within_trans w bl ly))
  have ph : ¬ CountDvd Q e o p h := fun hit => pl (cd_trans w hit (cover h hh nh hm'))
  have pm : ¬ Within Q e o p m := fun hit => pl (cover p hp.1 hp.2.1 hit)
  have cp := (bds_bound w (.inl hp.1) hc).resolve_right (fun pc => pm (within_trans w pc cm))
  obtain ⟨a,ha,ap,xa⟩ := bv_reduce w hp (count_one w)
    (fun hit => bp_odd_one w hp (bhc_signed hit)) hx am_one_left
  obtain ⟨j,_,pp⟩ := cd_mul w hp.1 hp.1
  obtain ⟨t,_,_,_,cell,_⟩ := (bq_grid w hp.1 hp.2.1 pp).2 a c ha hc ap cp
  have atT : BVCell Q e o p x c t := ⟨a,c,cell,ap,cp,xa,bv_equal w hp am_refl⟩
  obtain ⟨n,nt,div⟩ := id cell
  exact ⟨p,t,n,a,hp,ph,fun pd => pm (within_trans w pd dm),cell,nt,div,
    bor_hit w hA hB hp err null atT,cp⟩

#print axioms bor_supply
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
