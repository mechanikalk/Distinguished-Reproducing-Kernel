import AbcRaisedRoot
import AbcRaisedTransfer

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

/-- Select the exponent before examining a pair. -/
theorem abc_raised_index (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (td : IntrinsicSum Q t e d)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o) :
    ∃ p j, am_mul Q e o k d p ∧ IntrinsicSum Q p t j ∧
      rc_count Q e o j ∧ ¬ SameRow Q j o := by
  obtain ⟨p,hp,kd⟩ := cd_mul w hk (rc_succ ht td)
  obtain ⟨j,pt⟩ := (an_group w).reversible.toProbeSum.total p t
  exact ⟨p,j,kd,pt,count_add w hp ht pt,abc_add_live w hp ht (aq_live w kd nk (roc_live w ht td)) pt⟩

theorem abc_raised_uniform (w : rw_marked Q e o f M D P)
    (hi : rc_count Q e o i) (ii : IntrinsicSum Q i i t) (td : IntrinsicSum Q t e d) :
    AbcUniform Q e o ↔ AbcRaisedUniform Q e o d := by
  constructor
  · intro all k hk nk
    obtain ⟨H,hH,nH,bound⟩ := all k hk nk
    exact ⟨H,hH,nH,fun a b c n r point _ x y z => bound a b c n r x y z point⟩
  intro all k hk nk
  have ht := count_add w hi hi ii
  obtain ⟨p,j,kd,pt,hj,nj⟩ := abc_raised_index w ht td hk nk
  obtain ⟨H,hH,nH,bound⟩ := all j hj nj
  refine ⟨H,hH,nH,?_⟩
  intro a b c n r R T Y point old
  obtain ⟨hc,_,_,_,hr,_⟩ := abc_positive w point
  obtain ⟨ck,⟨l,kl,rl⟩,HT⟩ := old
  refine (abc_order w (abc_power_count w hc ck) (count_mul w hH (abc_power_count w hr rl) HT)).resolve_right ?_
  intro ex
  obtain ⟨x,y,z,m,s,q,h,u,g,A,B,v,V,data⟩ := abc_raised_data w point hi ii td
  have parts := data
  obtain ⟨ax,by',newPoint,_⟩ := parts
  obtain ⟨Z,U,F,newRead,_⟩ := abc_reading_exists w newPoint hj hH nH
  exact read_no_back w (abc_raised_same w point ht td data kd pt hH nH ⟨ck,⟨l,kl,rl⟩,HT⟩ ex newRead)
    (bound x y z m s newPoint ⟨a,b,point.1,point.2.1,ax,by'⟩ Z U F newRead)

theorem abc_raised_root (w : rw_marked Q e o f M D P)
    (hi : rc_count Q e o i) (ii : IntrinsicSum Q i i t) (td : IntrinsicSum Q t e d) :
    AbcUniform Q e o ↔ AbcRaisedRoot Q e o d := by
  refine ⟨abc_raised_root_forward w d,fun root => abc_tail_uniform w ?_⟩
  intro k hk nk
  have ht := count_add w hi hi ii
  obtain ⟨p,j,kd,pt,hj,nj⟩ := abc_raised_index w ht td hk nk
  obtain ⟨Y,hY,nY,bound⟩ := abc_raised_root_bound w root hj nj
  obtain ⟨L,jL⟩ := (an_group w).reversible.toProbeSum.total j e
  refine ⟨Y,hY,nY,?_⟩
  intro a b c n r l R T point kl ck rl ex
  obtain ⟨x,y,z,m,s,q,h,u,g,A,B,v,V,data⟩ := abc_raised_data w point hi ii td
  have parts := data
  obtain ⟨ax,by',newPoint,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cz,_⟩ := parts
  obtain ⟨hz,nz,_,_,hs,ns,_⟩ := abc_positive w newPoint
  obtain ⟨Z,zj,_⟩ := abc_power w hz nz hj
  obtain ⟨U,sL,_⟩ := abc_power w hs ns (rc_succ hj jL)
  have nextEx := abc_raised_same w point ht td data kd pt (count_one w) (am_one_live w)
    ⟨ck,⟨l,kl,rl⟩,am_one_left⟩ ex ⟨zj,⟨L,jL,sL⟩,am_one_left⟩
  exact within_trans w cz (bound x y z m s L Z U newPoint
    ⟨a,b,point.1,point.2.1,ax,by'⟩ jL zj sL nextEx)

#print axioms abc_raised_index
#print axioms abc_raised_uniform
#print axioms abc_raised_root
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
