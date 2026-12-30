import BPtMark
import BPtSpread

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

/-- Keep one point, both signs, and the earlier marked list fixed.
    The same separation factor works at all sufficiently late primes
    for every lower cutoff and each odd-clearable comparison. -/
theorem bpt_fixed (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e j) (prime : CountPrime Q e o j)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (list : BVList Q e o A B i F)
    (pt : BUPoint Q e o A B x y) (fresh : BVFresh Q F x) (pole : BPoAt Q e o j j x) :
    BPtSeen Q e o A B h j F G x y := by
  have grp := an_group w
  obtain ⟨z,yz,_⟩ := grp.inverse y
  obtain ⟨v,zv⟩ := grp.reversible.onto z y
  have no := (bpt_pole w two prime hA hB pt yz zv).mp pole
  have nv : ¬ Whole Q e o v := fun hv => no (bpo_whole w prime hv)
  have rz := zr_neg w pt.2.1 yz
  have rv := zr_sub w pt.2.1 rz zv
  have ny : ¬ Whole Q e o y := fun hy => nv
    (whole_add w hy hy (show IntrinsicSum Q y y v from by
      obtain ⟨r,yy⟩ := grp.reversible.toProbeSum.total y y
      have zr := az_rotate w (an_swap w yz) yy (grp.reversible.toProbeSum.zero (ra_origin w) y).1
      exact (ag_rows w am_refl am_refl (grp.cancel zr zv am_refl)).mp yy))
  obtain ⟨k,hk,nk,spread⟩ := bpt_spread w pt.2.1 rz zv nv
  refine ⟨pt.1,pt.2.1,z,k,yz,hk,nk,?_⟩
  intro g rg clear b hb
  have ne : ¬ SameRow Q v g := fun vg => no (bpo_clear_move w clear (am_rev vg))
  have pairs := bor_pair w hA hB mask nh path list pt fresh ny yz b hb
  refine bv_map (bv_join w pairs (bv_join w spread (bv_separate w rv rg ne))) ?_
  rintro p hp ⟨⟨c,r,a,l,m,t,u,bc,br,cr,lt,mu,yt,zu,diff,left,right⟩,width,avoid⟩
  have yc := bam_cell w hp yt lt left.2.2.2.1
  have zr := bam_cell w hp zu mu right.2.2.2.1
  have apart : ¬ SameRow Q c r := by
    intro eq
    obtain ⟨s,_,pp⟩ := cd_mul w hp.1 hp.1
    have atC : BQCell Q e o p t a c := ⟨l,lt,left.2.2.2.1⟩
    have atR : BQCell Q e o p u a r := ⟨m,mu,right.2.2.2.1⟩
    obtain ⟨_,_,_,_,_,one⟩ := (bq_grid w hp.1 hp.2.1 pp).2 a c
      left.2.2.2.1.2.1 left.2.2.2.1.1 left.2.2.2.1.2.2.1 left.2.2.2.2.1
    exact diff (am_trans (am_rev (one t a c am_refl am_refl atC)) (one u a r am_refl eq atR))
  rcases bds_bound w (.inl right.2.2.2.1.1) left.2.2.2.1.1 with low|le
  · obtain ⟨d,gap⟩ := bpt_pair w cr low left right
    obtain ⟨q,dq,_⟩ := grp.inverse d
    have mark : BPtMark Q e o A B h F G x y z c p a l d q := ⟨gap,t,lt,.inr ⟨yt,dq⟩⟩
    obtain ⟨s,_,kd⟩ := cd_mul w hk gap.1
    exact ⟨c,a,l,d,q,s,bc,mark,kd,width c r d s yc zr gap.1 (.inl (bpt_align w gap cr)) kd,
      avoid q (bpt_residue w yz zv mark)⟩
  have low := (bds_bound w (.inl left.2.2.2.1.1) right.2.2.2.1.1).resolve_right
    (fun back => apart (count_bound_antisymm w back le))
  obtain ⟨d,gap⟩ := bpt_pair w (an_swap w cr) low right left
  have mark : BPtMark Q e o A B h F G x y z r p a m d d := ⟨gap,u,mu,.inl ⟨zu,am_refl⟩⟩
  obtain ⟨s,_,kd⟩ := cd_mul w hk gap.1
  exact ⟨r,a,m,d,d,s,br,mark,kd,width c r d s yc zr gap.1 (.inr (bpt_align w gap (an_swap w cr))) kd,
    avoid d (bpt_residue w yz zv mark)⟩

#print axioms bpt_fixed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
