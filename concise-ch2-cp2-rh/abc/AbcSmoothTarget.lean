import AbcSmoothCount
import AbcSmoothLift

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

/-- A bound below the square root of the support parameter s.
    The count includes every label in the strip. -/
def AbcSmoothTarget (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ k l, rc_count Q e o k → (¬ SameRow Q k o) → IntrinsicSum Q k e l →
    ∃ T, rc_count Q e o T ∧ (¬ SameRow Q T o) ∧
      ∀ s, rc_count Q e o s → Smaller Q e o T s →
        ∃ V z, rc_count Q e o V ∧ am_mul Q e o V V z ∧ Smaller Q e o z s ∧
          AbcAtMost Q e o V (AbcSmoothEntry Q e o s k l)

theorem abc_smooth_above (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hs : rc_count Q e o s)
    (ab : Within Q e o a b) (bs : Smaller Q e o b s) : Smaller Q e o a s :=
  (abc_order w hs ha).resolve_left (fun sa => read_no_back w bs (within_trans w sa ab))

/-- With a bound at 8k, every label eventually has j^4 ≤ s.
    The same threshold works across the entire support family. -/
theorem abc_smooth_forward (w : rw_marked Q e o f M D P)
    (all : AbcUniform Q e o) : AbcSmoothTarget Q e o := by
  intro k l hk nk kl
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨i,two⟩ := plus e e
  obtain ⟨d,four⟩ := plus i i
  obtain ⟨m,dd⟩ := plus d d
  have hi := rc_succ (count_one w) two
  have hd := count_add w hi hi four
  have nd := abc_add_live w hi hi (roc_live w (count_one w) two) four
  obtain ⟨p,hp,km⟩ := cd_mul w hk (count_add w hd hd dd)
  obtain ⟨h,hh,nh,est⟩ := all p hp (aq_live w km nk (abc_add_live w hd hd nd dd))
  obtain ⟨T,hT,nT,small⟩ := abc_smooth_small w two four
  obtain ⟨H,Th⟩ := plus T h
  have hH := count_add w hT hh Th
  refine ⟨H,hH,abc_add_live w hT hh nT Th,?_⟩
  intro s hs Hs
  have Ts := abc_smooth_above w hT hs ⟨h,hh,Th⟩ Hs
  have hs' := abc_smooth_above w hh hs ⟨T,hT,an_swap w Th⟩ Hs
  obtain ⟨i',hi',_,si⟩ := Hs
  have ns := abc_add_live w hH hi' (abc_add_live w hT hh nT Th) si
  obtain ⟨V,z,hV,VV,zs,cap⟩ := small s k l hs Ts hk nk kl
  refine ⟨V,z,hV,VV,zs,abc_fewer cap ?_⟩
  intro a b j hit
  refine ⟨hit,?_⟩
  obtain ⟨sa,sb,cop,hj,nj,c,x,y,Z,t,sum,sc,ck,sk,_,jy,tx,_⟩ := hit
  obtain ⟨n,r,point,rs⟩ := abc_smooth_point w hs sa sb cop sum sc
  obtain ⟨u,jd,_⟩ := abc_power w hj nj hd
  have bound : AbcEstimate Q e o c r p h := fun A B C => est a b c n r A B C point
  exact ⟨u,jd,abc_smooth_lift w point hs ns rs hd nd dd km hh nh hs' bound hj nj ck sk jy tx jd⟩

#print axioms AbcSmoothTarget
#print axioms abc_smooth_above
#print axioms abc_smooth_forward
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
