import AbcSmoothEntry

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b k l s U W : X}

/-- Repeat the positive labels with the summands reversed. The first
    summand distinguishes the two halves and the label fixes the
    position within that half, all up to agreement of rows. -/
theorem abc_smooth_both (w : rw_marked Q e o f M D P)
    (different : ¬ SameRow Q a b) (hU : rc_count Q e o U) (uu : IntrinsicSum Q U U W)
    (cap : AbcAtMost Q e o s (AbcSmoothEntry Q e o s k l))
    (fill : ∀ j, rc_count Q e o j → (¬ SameRow Q j o) → Within Q e o j U →
      AbcSmoothEntry Q e o s k l a b j) : Within Q e o W s := by
  have group := an_group w
  have plus := group.reversible.toProbeSum.total
  have half {i : X} (hi : rc_count Q e o i) (iu : Smaller Q e o i U) :
      ∃ j, IntrinsicSum Q i e j ∧ AbcSmoothEntry Q e o s k l a b j := by
    obtain ⟨g,hg,ng,ig⟩ := iu
    obtain ⟨d,hd,de⟩ := (rc_cases hg).resolve_left ng
    obtain ⟨j,ij⟩ := plus i e
    have ju : Within Q e o j U :=
      ⟨d,hd,an_swap w (az_rotate w de (an_swap w ij) (an_swap w ig))⟩
    exact ⟨j,ij,fill j (rc_succ hi ij) (roc_live w hi ij) ju⟩
  refine cap W (fun i p _ j =>
    (SameRow Q p a ∧ IntrinsicSum Q i e j) ∨
    (SameRow Q p b ∧ ∃ t, IntrinsicSum Q U t i ∧ IntrinsicSum Q t e j))
    (count_add w hU hU uu) ?_ ?_
  · intro i hi iw
    rcases abc_order w hU hi with ⟨t,ht,ut⟩|iu
    · obtain ⟨g,hg,ng,ig⟩ := iw
      obtain ⟨z,tg⟩ := plus t g
      have zu := group.cancel (az_rotate w ut tg ig) uu am_refl
      have tu : Smaller Q e o t U := ⟨g,hg,ng,(ag_rows w am_refl am_refl zu).mp tg⟩
      obtain ⟨j,tj,sa,sb,cop,hj,nj,c,x,y,z',v,sum,rest⟩ := half ht tu
      exact ⟨b,a,j,.inr ⟨am_refl,t,ut,tj⟩,sb,sa,fun p hp pb pa => cop p hp pa pb,
        hj,nj,c,x,y,z',v,an_swap w sum,rest⟩
    obtain ⟨j,ij,hit⟩ := half hi iu
    exact ⟨a,b,j,.inl ⟨am_refl,ij⟩,hit⟩
  intro i h p _ j q _ m first second pq _ jm
  rcases first with ⟨pa,ij⟩|⟨pb,t,ut,tj⟩
  · rcases second with ⟨_,hm⟩|⟨qb,_⟩
    · exact rc_injective w ij hm jm
    exact (different (am_trans (am_rev pa) (am_trans pq qb))).elim
  rcases second with ⟨qa,_⟩|⟨_,v,uv,vm⟩
  · exact (different (am_trans (am_rev qa) (am_trans (am_rev pq) pb))).elim
  exact group.single ((ag_rows w am_refl (rc_injective w tj vm jm) am_refl).mp ut) uv

#print axioms abc_smooth_both
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
