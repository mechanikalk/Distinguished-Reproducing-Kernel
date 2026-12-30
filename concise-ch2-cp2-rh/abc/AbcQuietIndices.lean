import AbcQuietPowers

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

variable {E L K : X}

/-- Choose m=t+4, g=mk, n=m(k+1), h=2n. The number of
    competing blocks uses a=g+3 places, their length b=n+t.
    This leaves exactly one place between a+b and h. -/
def AbcQuietIndices (Q : X → X → Prop) (e o k t E m g l n h i a b K : X) : Prop :=
  IntrinsicSum Q e e E ∧ (∃ d L, IntrinsicSum Q E e d ∧
    IntrinsicSum Q t e L ∧ IntrinsicSum Q d L m) ∧
  am_mul Q e o m k g ∧ IntrinsicSum Q k e l ∧ am_mul Q e o m l n ∧
  IntrinsicSum Q n n h ∧ IntrinsicSum Q g E i ∧ IntrinsicSum Q i e a ∧
  IntrinsicSum Q n t b ∧ IntrinsicSum Q a b K ∧ IntrinsicSum Q K e h

theorem abc_quiet_indices (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (ht : rc_count Q e o t) :
    ∃ E m g l n h i a b K, AbcQuietIndices Q e o k t E m g l n h i a b K ∧
      rc_count Q e o m ∧ rc_count Q e o g ∧ rc_count Q e o n ∧
      rc_count Q e o a ∧ rc_count Q e o b ∧ Within Q e o g h ∧ Within Q e o a n := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨E,two⟩ := plus e e
  obtain ⟨d,Ed⟩ := plus E e
  obtain ⟨L,tL⟩ := plus t e
  obtain ⟨m,dL⟩ := plus d L
  have hE := rc_succ (count_one w) two
  have hm := count_add w (rc_succ hE Ed) (rc_succ ht tL) dL
  obtain ⟨g,hg,mk⟩ := cd_mul w hm hk
  obtain ⟨l,kl⟩ := plus k e
  obtain ⟨n,hn,ml⟩ := cd_mul w hm (rc_succ hk kl)
  have gm := ag_distrib w kl mk (am_one_right w (cd_axis w hm)) ml
  obtain ⟨h,nn⟩ := plus n n
  obtain ⟨i,gE⟩ := plus g E
  obtain ⟨a,ia⟩ := plus i e
  have gd := (rc_add_step w Ed gE).mpr ia
  have aL := an_swap w (az_rotate w (an_swap w dL) (an_swap w gd) (an_swap w gm))
  obtain ⟨b,nt⟩ := plus n t
  obtain ⟨y,by'⟩ := plus b e
  have nL := (rc_add_step w tL nt).mpr by'
  obtain ⟨K,ab⟩ := plus a b
  have Kh := (rc_add_step w by' ab).mp (az_rotate w aL (an_swap w nL) nn)
  have gh := within_trans w (show Within Q e o g n from ⟨m,hm,gm⟩)
    (show Within Q e o n h from ⟨n,hn,nn⟩)
  exact ⟨E,m,g,l,n,h,i,a,b,K,⟨two,⟨d,L,Ed,tL,dL⟩,mk,kl,ml,nn,gE,ia,nt,ab,Kh⟩,
    hm,hg,hn,rc_succ (count_add w hg hE gE) ia,count_add w hn ht nt,gh,L,rc_succ ht tL,aL⟩

#print axioms AbcQuietIndices
#print axioms abc_quiet_indices
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
