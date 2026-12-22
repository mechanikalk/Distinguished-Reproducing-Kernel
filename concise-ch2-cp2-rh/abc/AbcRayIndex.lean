import AbcRayAxes

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Start at the symmetric square and take t outer steps. Both the
    index and the power in the two readings are fixed before c.
    For p = 2^t, the new index satisfies j+1 = 4p(k+1). -/
theorem abc_ray_index (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hk : rc_count Q e o k) (kl : IntrinsicSum Q k e l)
    (dt : rpow_at Q e o d t p) :
    ∃ q V j i, am_mul Q e o d p q ∧ am_mul Q e o d q V ∧
      rc_count Q e o j ∧ (¬ SameRow Q j o) ∧ IntrinsicSum Q j e i ∧ am_mul Q e o V l i ∧
      ∀ c, AbcEarlyHeight Q e o k c →
        ∃ A B C, AbcFirstPoint Q e o d j A B C ∧ Within Q e o c C ∧ AbcRayAxes Q e o q A C := by
  have plus := (an_group w).reversible.toProbeSum.total
  have hd := rc_succ (count_one w) two
  refine rpow_induct dt (fun _ r => ∃ q V j i, am_mul Q e o d r q ∧ am_mul Q e o d q V ∧
    rc_count Q e o j ∧ (¬ SameRow Q j o) ∧ IntrinsicSum Q j e i ∧ am_mul Q e o V l i ∧
    ∀ c, AbcEarlyHeight Q e o k c →
      ∃ A B C, AbcFirstPoint Q e o d j A B C ∧ Within Q e o c C ∧ AbcRayAxes Q e o q A C) ?_ ?_
  · intro _ r _ re
    obtain ⟨V,_,dd⟩ := cd_mul w hd hd
    obtain ⟨s,ls⟩ := plus l k
    obtain ⟨n,ll⟩ := plus l l
    have sn := abc_fan_next w kl ls ll
    obtain ⟨j,nj⟩ := plus n s
    obtain ⟨i,nn⟩ := plus n n
    have hs := count_add w (rc_succ hk kl) hk ls
    have hn := rc_succ hs sn
    have hj := count_add w hn hs nj
    exact ⟨d,V,j,i,am_move w (am_one_right w (cd_axis w hd)) am_refl (am_rev re) am_refl,
      dd,hj,abc_add_live w hn hs (roc_live w hs sn) nj,abc_fan_next w sn nj nn,
      am_compose w dd ((ri_double w two).mpr ll) ((ri_double w two).mpr nn),
      fun _ => abc_ray_seed w two hj ⟨l,s,n,kl,ls,sn,nj⟩⟩
  rintro _ _ r R dr ⟨q,V,j,i,dq,qV,hj,_,ji,vl,send⟩ _ dR
  obtain ⟨U,_,dV⟩ := cd_mul w hd (count_mul w hd (count_mul w hd (abc_power_count w hd dr) dq) qV)
  obtain ⟨J,ij⟩ := plus i j
  obtain ⟨I,ii⟩ := plus i i
  have hi := rc_succ hj ji
  refine ⟨V,U,J,I,am_move w qV am_refl (am_congr w dq dR am_refl am_refl) am_refl,
    dV,count_add w hi hj ij,abc_add_live w hi hj (roc_live w hj ji) ij,abc_fan_next w ji ij ii,
    am_compose w dV vl ((ri_double w two).mpr ii),?_⟩
  intro c pick
  obtain ⟨A,B,C,first,cC,axes⟩ := send c pick
  obtain ⟨E,F,G,Z,_,_,AC,ZZ,_,_,prod,da,db,_,next⟩ := (abc_first_branch w two ji ij first).2
  obtain ⟨_,_,_,pt,_⟩ := first
  have hZ := count_add w pt.1 (abc_positive w pt).1 AC
  have CZ : Within Q e o C Z := ⟨A,pt.1,an_swap w AC⟩
  exact ⟨E,F,G,next,within_trans w cC (within_trans w CZ (count_square_bound w hZ ZZ)),
    abc_ray_double w two qV axes AC ZZ prod da db⟩

#print axioms abc_ray_index
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
