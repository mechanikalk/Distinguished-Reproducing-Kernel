import AbcEncoded
import AbcColumns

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

variable {A B C E F G H I J K L N R S T U V W Y Z : X}

/-- Fix the number of slots and the three codes of their leading
    positions. The scale, factor digits and products can still vary. -/
def AbcPattern (Q : X → X → Prop) (e o k l A C E a b c : X) : Prop :=
  ∃ d j B p q i m n U V W x y z r v u, IntrinsicSum Q k e d ∧ IntrinsicSum Q d e j ∧
    AbcScale Q e o d c B ∧ IntrinsicSum Q l l p ∧ IntrinsicSum Q p l q ∧
    AbcEncoded Q e o B k l a i U x A ∧ AbcEncoded Q e o B k l b m V y C ∧
    AbcEncoded Q e o B k l c n W z E ∧ Within Q e o U j ∧ Within Q e o V j ∧
    Within Q e o W j ∧ IntrinsicSum Q x y r ∧ IntrinsicSum Q r z v ∧
    IntrinsicSum Q v q u ∧ Smaller Q e o u k

theorem abc_pattern_short (w : rw_marked Q e o f M D P)
    (pat : AbcPattern Q e o k l A C E a b c) : AbcShort Q e o k a b c := by
  obtain ⟨d,j,B,p,q,i,m,n,U,V,W,x,y,z,r,v,u,kd,dj,base,lp,pq,
    ai,bm,cn,uj,vj,wj,xy,rz,vu,uk⟩ := pat
  have left := abc_encoded_layout ai
  have mid := abc_encoded_layout bm
  have right := abc_encoded_layout cn
  have hi := (abc_groups_power w (abc_layout_groups left)).2.1
  have hm := (abc_groups_power w (abc_layout_groups mid)).2.1
  have hn := (abc_groups_power w (abc_layout_groups right)).2.1
  obtain ⟨t,ht,im⟩ := cd_mul w hi hm
  obtain ⟨s,_,tn⟩ := cd_mul w ht hn
  exact ⟨d,j,B,l,p,q,s,v,u,kd,dj,base,lp,pq,
    ⟨i,m,n,t,x,y,z,r,⟨U,left,uj⟩,⟨V,mid,vj⟩,⟨W,right,wj⟩,im,tn,xy,rz⟩,vu,uk⟩

/-- The same finite ranges work for every base and every height. -/
theorem abc_short_pattern (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o) (kN : rpow_at Q e o k k N)
    (short : AbcShort Q e o k a b c) :
    ∃ l A C E, rc_count Q e o l ∧ rc_count Q e o A ∧ rc_count Q e o C ∧ rc_count Q e o E ∧
      Within Q e o l k ∧ Within Q e o A N ∧ Within Q e o C N ∧ Within Q e o E N ∧
      AbcPattern Q e o k l A C E a b c := by
  obtain ⟨d,j,B,l,p,q,_,v,u,kd,dj,base,lp,pq,
    ⟨i,m,n,_,x,y,z,r,⟨U,left,uj⟩,⟨V,mid,vj⟩,⟨W,right,wj⟩,_,_,xy,rz⟩,vu,uk⟩ := short
  have hB := base.1
  have eB := base.2.1
  have hl := (abc_groups_power w (abc_layout_groups left)).1
  obtain ⟨_,bx,_⟩ := (abc_layout_bounds w hB eB left).2.1.2
  obtain ⟨_,by',_⟩ := (abc_layout_bounds w hB eB mid).2.1.2
  obtain ⟨_,bz,_⟩ := (abc_layout_bounds w hB eB right).2.1.2
  obtain ⟨lk,xk,yk,zk⟩ := abc_slots w hl (rpow_count bx) (rpow_count by') (rpow_count bz)
    hk lp pq xy rz vu uk
  obtain ⟨A,hA,aN,ai⟩ := abc_encode_bound w hk nk hB eB left xk lk kN
  obtain ⟨C,hC,cN,bm⟩ := abc_encode_bound w hk nk hB eB mid yk lk kN
  obtain ⟨E,hE,eN,cn⟩ := abc_encode_bound w hk nk hB eB right zk lk kN
  exact ⟨l,A,C,E,hl,hA,hC,hE,lk,aN,cN,eN,
    d,j,B,p,q,i,m,n,U,V,W,x,y,z,r,v,u,kd,dj,base,lp,pq,ai,bm,cn,uj,vj,wj,xy,rz,vu,uk⟩

#print axioms AbcPattern
#print axioms abc_pattern_short
#print axioms abc_short_pattern
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
