import BGdReturn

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

/-- A blank prefix contributes no negative charge. -/
theorem bnp_block_zero (w : rw_marked Q e o f M D P)
    (blank : ∀ d y, rc_count Q e o d → ¬ SameRow Q d o →
      Within Q e o d b → G d y → SameRow Q y o)
    (scan : BOScan Q e o (BACharge Q e o G l) o n v) (nb : Within Q e o n b) :
    SameRow Q v o := by
  refine scan (fun i u => Within Q e o i b → SameRow Q u o)
    (fun _ _ _ uo _ => uo) ?_ nb
  intro j d s t hj prev jd step db
  have hd := rc_succ hj jd
  have nd := roc_live w hj jd
  obtain ⟨_,v,⟨_,y,dy,sign⟩,sv⟩ := step.resolve_right (fun no => no.1 (cd_zero w hd am_refl))
  have vo : SameRow Q v o := by
    rcases sign with ⟨_,vo⟩|⟨a,z,ly,dv,az⟩
    · exact vo
    have ao := (am_zero w ly).mpr (.inr (blank d y hd nd db dy))
    exact ((am_zero w dv).mp ((rc_add_zero w ao).mp (an_swap w az))).resolve_left nd
  exact am_trans (am_rev ((rc_add_zero w vo).mp sv))
    (prev (within_trans w ⟨e,count_one w,jd⟩ db))

/-- At a retained negative coefficient, writing l = d q gives
    v = −q x and d u = −m x. Thus m v = l u. At a discarded
    coefficient the filtered charge vanishes. -/
theorem bnp_block_term (w : rw_marked Q e o f M D P)
    (filter : ∀ x y, F d x → G d y → SameRow Q y o ∨ SameRow Q y x)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (hl : rc_count Q e o l) (hm : rc_count Q e o m) (dl : CountDvd Q e o d l)
    (full : BACharge Q e o F m d u) (part : BACharge Q e o G l d v)
    (mv : am_mul Q e o m v s) (lu : am_mul Q e o l u t) : Within Q e o s t := by
  obtain ⟨hu,x,dx,sign⟩ := full
  obtain ⟨hv,y,dy,read⟩ := part
  have zero : SameRow Q v o → Within Q e o s t := fun vo =>
    ⟨t,count_mul w hl hu lu,an_swap w ((rc_add_zero w ((am_zero w mv).mpr (.inr vo))).mpr am_refl)⟩
  rcases read with ⟨_,vo⟩|⟨a,b,ly,dv,ab⟩
  · exact zero vo
  have pos : rc_count Q e o y → Within Q e o s t := by
    intro hy
    have bo := (ro_proper w (roc_nonnegative w (count_mul w hl hy ly))
      (roc_nonnegative w (count_mul w hd hv dv)) ab).2
    exact zero (((am_zero w dv).mp bo).resolve_left nd)
  rcases filter x y dx dy with yo|yx
  · exact pos (rc_null yo)
  rcases sign with ⟨hx,_⟩|⟨c,r,mx,du,cr⟩
  · exact pos (count_move w hx (am_rev yx))
  obtain ⟨q,hq,dq⟩ := dl
  obtain ⟨z,qx,_⟩ := am_total w (cd_axis w hq) x
  have dz := bhc_assoc w dq qx (am_move w ly am_refl yx am_refl)
  obtain ⟨i,zv⟩ := (an_group w).reversible.toProbeSum.total z v
  obtain ⟨j,di,_⟩ := am_total w (cd_axis w hd) i
  have io := ((am_zero w di).mp ((an_group w).single (ag_distrib w zv dz dv di) ab)).resolve_left nd
  obtain ⟨k,mz,_⟩ := am_total w (cd_axis w hm) z
  have ks := ag_distrib w ((ag_rows w am_refl am_refl io).mp zv) mz mv (am_zero_right w (cd_axis w hm))
  have kt := ag_distrib w cr (packet_commute w mx qx mz)
    (bhc_assoc w (aq_comm w dq (cd_axis w hq)) du lu) (am_zero_right w (cd_axis w hq))
  exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (an_unique w ks kt)⟩

#print axioms bnp_block_zero
#print axioms bnp_block_term
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
