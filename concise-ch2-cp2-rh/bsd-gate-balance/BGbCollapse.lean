import BGbList
import BGbReverse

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

/-- Any list of actual points has the same complementary test.
    Neither independence nor fading is used to remove the list. -/
theorem bgb_collapse (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (ar : Box Q e o A r) (br : Box Q e o B r)
    (mask : BUMask Q e o A B h) (hp : CountPrime Q e o p)
    (wide : BCeWide Q e o r p) (grid : BUCount Q e o A B p N)
    (list : BCeList Q e o r k F) (hits : ∀ x y, F x y → BUPoint Q e o A B x y) :
    BGbAt Q e o A B i j m k p F G ↔
    ∃ a y v u, rc_count Q e o a ∧ IntrinsicSum Q a e p ∧
      rpow_at Q e o a i y ∧ rpow_at Q e o p j v ∧ am_mul Q e o N y u ∧
      BGbCheck Q e o m v u (BODiv Q e o (BFsKeep Q o (fun x => ¬ BFsInside Q e o p x) G)) := by
  obtain ⟨l,_,_,⟨a,s,d,t,read,_,ae,dl,all,_⟩,exactly⟩ := bgb_list w hr ar br mask hp wide list
  obtain ⟨_,_,_,same⟩ := bu_count w (be_integer w ar) (be_integer w br) hp
  have tN := am_trans (am_rev (same p t am_refl all)) (same p N am_refl grid)
  have dk := (ag_rows w am_refl (am_rev (exactly.mpr hits)) tN).mp dl
  constructor
  · rintro ⟨_,_,_,_,x,y,v,u,other,be,bk,hx,xe,xy,pv,by',test⟩
    have eq := (an_group w).single (bgb_refit w read ae other be bk) dk
    exact ⟨x,y,v,u,hx,xe,xy,pv,am_move w by' eq am_refl am_refl,test⟩
  · rintro ⟨x,y,v,u,hx,xe,xy,pv,Ny,test⟩
    exact ⟨a,s,d,N,x,y,v,u,read,ae,dk,hx,xe,xy,pv,Ny,test⟩

/-- With all marks removed the same fixed precision, on the actual
    grid at every retained prime, is exactly the original fading test. -/
theorem bgb_solo (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (ij : IntrinsicSum Q i e j)
    (eight : BGbEight Q e m) :
    BOFades Q e o (BUCoeff Q e o A B h) j ↔
    ∀ p N, CountPrime Q e o p → ¬ CountDvd Q e o p h → BUCount Q e o A B p N →
    ∃ a y v u, rc_count Q e o a ∧ IntrinsicSum Q a e p ∧
      rpow_at Q e o a i y ∧ rpow_at Q e o p j v ∧ am_mul Q e o N y u ∧
      BGbCheck Q e o m v u (BODiv Q e o (BFsKeep Q o (fun x => ¬ BFsInside Q e o p x) G)) := by
  have hi := (bo_layer w (bu_reading w hA hB mask).1 path).1
  constructor
  · intro fade p N hp ph grid
    obtain ⟨_,_,_,_,scan,ce⟩ := id grid
    have hc := (count_read_counts w scan).2.1
    obtain ⟨a,ha,ae⟩ := (rc_cases hp.1).resolve_left hp.2.1
    obtain ⟨v,_,pv,_⟩ := rpow_total w (cd_axis w hp.1) (rc_succ hi ij)
    obtain ⟨y,_,ay,_⟩ := rpow_total w (cd_axis w ha) hi
    obtain ⟨u,_,Ny⟩ := cd_mul w (rc_succ hc ce) (bmo_count w ha ay)
    exact ⟨a,y,v,u,ha,ae,ay,pv,Ny,bgb_observe w hA hB mask path ij eight fade hp ph ha ae
      pv ay (rc_succ hc ce) (roc_live w hc ce) grid Ny⟩
  · intro all
    have ho : rc_count Q e o o := rc_null am_refl
    refine bgb_reverse w hA hB mask nh path ij eight ho ho ?_
    intro t ht
    obtain ⟨r,hr,ar,br,_⟩ := bce_cover w hA hB (bcu_empty (s := o) am_refl)
    have hh := ((bu_mask w hA hB).2 h mask).1
    obtain ⟨p,hp,ph,wide,_,tp⟩ := bgb_region w hh nh hr (bv_keep hh nh) ht
    have list : BCeList Q e o r o (fun _ _ => False) := fun _ start _ => start o am_refl
    obtain ⟨l,hl,lo,split,_⟩ := bgb_list w hr ar br mask hp wide list
    obtain ⟨N,grid,_⟩ := bu_count w hA hB hp
    exact ⟨p,hp,tp,ph,l,o,_,hl,lo,ho,bo_inside w,split,
      (bgb_collapse w hr ar br mask hp wide grid list (fun _ _ bad => bad.elim)).mpr
        (all p N hp ph grid)⟩

#print axioms bgb_collapse
#print axioms bgb_solo
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
