import AbcMirrorConstruct
import AbcMirrorPower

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

variable {A B C H K L R S U V : X}

/-- The original rows determine the lifted height and radical,
    independently of all choices of the names in the construction. -/
theorem abc_mirror_unique (w : rw_marked Q e o f M D P)
    (left : AbcMirrorImage Q e o a b c r K s)
    (right : AbcMirrorImage Q e o A B C R L S)
    (aA : SameRow Q a A) (bB : SameRow Q b B) : SameRow Q K L ∧ SameRow Q s S := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,out,legs,form⟩ := left
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,out',legs',form'⟩ := right
  obtain ⟨uU,vV⟩ := abc_mirror_form_unique w legs.1 legs'.1 form form' aA bB
  have ii := am_congr w legs.2.2.2.1 legs'.2.2.2.1 uU uU
  have jj := am_congr w legs.2.2.2.2.1 legs'.2.2.2.2.1 vV vV
  obtain ⟨KL,_,sS⟩ := abc_point_unique w out out' ii jj
  exact ⟨KL,sS⟩

/-- The exponent p is fixed by p+1 = 4(k+1). -/
def AbcMirrorIndex (Q : X → X → Prop) (e k p : X) : Prop :=
  ∃ l j t, IntrinsicSum Q k e l ∧ IntrinsicSum Q l k j ∧
    IntrinsicSum Q j e t ∧ IntrinsicSum Q t j p

theorem abc_mirror_index (w : rw_marked Q e o f M D P) (hk : rc_count Q e o k) :
    ∃ p, rc_count Q e o p ∧ (¬ SameRow Q p o) ∧ AbcMirrorIndex Q e k p := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨l,kl⟩ := plus k e
  obtain ⟨j,lj⟩ := plus l k
  obtain ⟨t,jt⟩ := plus j e
  obtain ⟨p,tp⟩ := plus t j
  have hj := count_add w (rc_succ hk kl) hk lj
  have ht := rc_succ hj jt
  exact ⟨p,count_add w ht hj tp,abc_add_live w ht hj (roc_live w hj jt) tp,l,j,t,kl,lj,jt,tp⟩

/-- The very same image works for every exponent and multiplier.
    At the unit multiplier the comparison descends without a loss. -/
theorem abc_mirror_descent (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r)
    (image : AbcMirrorImage Q e o a b c r K s) (index : AbcMirrorIndex Q e k p)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (dd : am_mul Q e o d d U) (UU : am_mul Q e o U U V)
    (bound : AbcEstimate Q e o K s p V) : AbcEstimate Q e o c r k d := by
  obtain ⟨hc,nc,_,_,hr,nr,_⟩ := abc_positive w point
  obtain ⟨hK,nK,hs,ns,_⟩ := abc_tri_data w image.1
  obtain ⟨x,_,cs⟩ := cd_mul w hc hs
  obtain ⟨y,_,rK⟩ := cd_mul w hr hK
  obtain ⟨g,hg,_,xg⟩ := abc_mirror_gain w hc hr nr image cs rK
  obtain ⟨_,z,_,_,_,_,C,_,_,hz,_,_,_,zz,_,_,_,cc,zC,_⟩ := image
  have hC := count_mul w hc hc cc
  obtain ⟨A,_,CC⟩ := cd_mul w hC hC
  obtain ⟨l,j,t,kl,lj,jt,tp⟩ := index
  exact abc_mirror_power w hc nc hr nr hK nK hs ns cc CC (abc_mul_mono w hz hC zC zC zz CC)
    cs rK ⟨g,hg,xg⟩ kl lj jt tp hd nd dd UU bound

#print axioms abc_mirror_unique
#print axioms AbcMirrorIndex
#print axioms abc_mirror_index
#print axioms abc_mirror_descent
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
