import BMdStep
import BMdSkip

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

/-- The induction counts the distance to a bound beyond the observation
    window. At its upper end the unit suffices. Each descent either
    restores one prime or leaves the surviving indices unchanged. -/
theorem bmd_down (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (ii : am_mul Q e o i i J) (jd : IntrinsicSum Q J e d) (dl : IntrinsicSum Q d d l)
    (hj : rc_count Q e o j) (lj : Within Q e o l j)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) (div : CountDvd Q e o h t)
    (cover : ∀ a, CountPrime Q e o a → Within Q e o a j → CountDvd Q e o a t)
    (hx : rc_count Q e o x) : BMdAt Q e o G j l t x := by
  obtain ⟨hi,data⟩ := bo_layer w (bu_reading w hA hB mask).1 path
  have one := bk_unit w (bu_start am_refl am_refl) path
  have hd := rc_succ (count_mul w hi hi ii) jd
  have hl := count_add w hd hd dl
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨z,jx⟩ := plus j x
  refine rc_induct hx (fun k => ∀ j t x z, rc_count Q e o j → Within Q e o l j →
    rc_count Q e o t → ¬ SameRow Q t o → CountDvd Q e o h t →
    (∀ a, CountPrime Q e o a → Within Q e o a j → CountDvd Q e o a t) →
    rc_count Q e o x → IntrinsicSum Q j k z → Within Q e o x z →
    BMdAt Q e o G j l t x) ?_ ?_ j t x z hj lj ht nt div cover hx jx ⟨j,hj,an_swap w jx⟩
  · rintro k ko j t x z hj _ ht nt _ cover hx jk ⟨a,ha,xa⟩
    have jz := (rc_add_zero w ko).mp jk
    exact bmd_base w data one hj hl ht nt cover hx
      ⟨a,ha,(ag_rows w am_refl am_refl jz).mpr xa⟩
  intro k b hk ih kb j t x z hj lj ht nt div cover hx jb xz
  obtain ⟨p,jp⟩ := plus j e
  obtain ⟨r,jk⟩ := plus j k
  have pk := bp_swap w jk ((rc_add_step w kb jk).mp jb) jp
  have hp := rc_succ hj jp
  have np := roc_live w hj jp
  have lp := within_trans w lj ⟨e,count_one w,jp⟩
  have skip : (CountPrime Q e o p → CountDvd Q e o p t) → BMdAt Q e o G j l t x :=
    fun last => bmd_skip w hj hl jp (ih p t x z hp lp ht nt div
      (bmd_next w jp cover last) hx pk xz)
  rcases hs_row_cases w p e with pe|ne
  · exact skip fun prime => (prime.2.2.1 pe).elim
  rcases count_split w hp np ne with prime|⟨a,c,ha,hc,ac,na,nc⟩
  · rcases cd_decide w hp ht with hit|miss
    · exact skip fun _ => hit
    obtain ⟨g,hg,pt⟩ := cd_mul w hp ht
    have tg : CountDvd Q e o t g := ⟨p,hp,aq_comm w pt (cd_axis w ht)⟩
    have later := bmd_next w jp (fun a ha aj => cd_trans w (cover a ha aj) tg)
      (fun _ => ⟨t,ht,pt⟩)
    refine bmd_step w hA hB mask path ii jd dl hj lj jp ht nt prime pt miss
      (fun ph => miss (cd_trans w ph div)) hx ?_
    exact fun y hy yx => ih p g y z hp lp hg (aq_live w pt np nt)
      (cd_trans w div tg) later hy pk (within_trans w yx xz)
  exact skip fun prime => ((prime.2.2.2 a c ha hc ac).elim na nc).elim

#print axioms bmd_down
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
