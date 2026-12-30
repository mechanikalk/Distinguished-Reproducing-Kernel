import BSqOmit
import BSqDifference
import BSqBracket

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

/-- Even allowing an arbitrary count u, a tail beginning at s
    forces p^j ≤ 2(s+2)^2. No fading or point hypothesis is used. -/
theorem bsq_cutoff (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (eight : BGbEight Q e m)
    (two : IntrinsicSum Q e e a) (prime : CountPrime Q e o a)
    (hp : CountPrime Q e o p) (ph : ¬ CountDvd Q e o p h) (pv : rpow_at Q e o p j v)
    (hu : rc_count Q e o u) (hs : rc_count Q e o s) :
    (∀ n, rc_count Q e o n → Within Q e o s n →
      BSqCheck Q e o m v u n (BODiv Q e o (BFsKeep Q o (fun x => ¬ BFsInside Q e o p x) G))) →
    ∀ c d t z, IntrinsicSum Q s e c → IntrinsicSum Q c e d → IntrinsicSum Q d d t →
      am_mul Q e o d t z → Within Q e o v z := by
  intro late c d t z sc cd dd dt
  have hc := rc_succ hs sc
  have hd := rc_succ hc cd
  obtain ⟨k,n,t',power,⟨f',hf,df⟩,dd',nt'⟩ := bsq_bracket w two hc d cd
  have nt := within_trans w nt'
    (show Within Q e o t' t from ⟨o,rc_null am_refl,
      (rc_add_zero w am_refl).mpr ((an_group w).single dd' dd)⟩)
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨b,cf⟩ := add c f'
  obtain ⟨i₁,sf⟩ := add s f'
  have be := bp_swap w cd df cf
  have ie := bp_swap w sc cf sf
  have hi := count_add w hs hf sf
  have hb := rc_succ hi ie
  have hn := rc_succ hb be
  have si : Within Q e o s i₁ := ⟨f',hf,sf⟩
  have sb := within_trans w si ⟨e,count_one w,ie⟩
  have sn := within_trans w sb ⟨e,count_one w,be⟩
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have out := bo_repeat_data w (bfs_keep w data (bfs_neg (bfs_inside w hp.1)))
  have hv := bmo_count w hp.1 pv
  obtain ⟨y,vv⟩ := add v v
  obtain ⟨x,_,nn⟩ := cd_mul w hn hn
  have yx := bsq_twice w out eight hv hu hi ie be nn
    (bsq_omit w hA hB mask path hp ph two prime power)
    (late _ hi si) (late _ hb sb) (late _ hn sn) vv
  have ht := count_add w hd hd dd
  obtain ⟨r,_,tt⟩ := cd_mul w ht ht
  have yr := within_trans w yx (bmo_mul w hn ht nt nt nn tt)
  have az := bhc_assoc w ((ri_double w two).mpr dd) dt tt
  exact be_order w prime.1 prime.2.1 hv (count_mul w hd ht dt)
    ((ri_double w two).mpr vv) az yr

#print axioms bsq_cutoff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
