import AbcReturnPart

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

/-- At the first input through h, compare the common divisors
    obtained by all full returns with those obtained by n. -/
def AbcReturnMaximum (Q : X → X → Prop) (e o k h n : X) : Prop :=
  ∀ x g, AbcFirstInput Q e o k h x → CountGCD Q e o x n g → AbcReturnPart Q e o x g

/-- A single output attains all the greatest common divisors. -/
def AbcReturnAll (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ k, rc_count Q e o k → (¬ SameRow Q k o) →
    ∃ n, AbcFullReturn Q e o n ∧ ∀ h, rc_count Q e o h → AbcReturnMaximum Q e o k h n

/-- Test only divisors of actual returns. A test missed by every
    output gives no obligation. Both inputs range over all counts. -/
def AbcReturnSelected (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ k, rc_count Q e o k → (¬ SameRow Q k o) →
    ∃ n, AbcFullReturn Q e o n ∧
      ∀ c m, AbcEarlyHeight Q e o k c → AbcFullReturn Q e o m →
        CountDvd Q e o c m → CountDvd Q e o c n

/-- The cutoff alone suffices. A common multiple of its positive
    heights passes the square test at every index. Each first input
    therefore divides this same multiple. -/
theorem abc_return_finite (w : rw_marked Q e o f M D P)
    (hh : rc_count Q e o h) :
    ∃ n, AbcFullReturn Q e o n ∧
      ∀ k j, Within Q e o j h → AbcReturnMaximum Q e o k j n := by
  obtain ⟨u,hu,nu,all⟩ := count_common_multiple w hh
  obtain ⟨v,_,uu⟩ := cd_mul w hu hu
  obtain ⟨n,ret,best⟩ := abc_return_parts w hu nu
  refine ⟨n,ret,?_⟩
  intro k j jh x g first gcd
  refine best x g first.1 ((first.2.2 u hu).mp ⟨v,uu,?_⟩) gcd
  intro c hc cj hit
  obtain ⟨_,_,_,_,_,_,_,ha,hb,na,_,sum,_⟩ := hit
  exact cd_trans w (all c hc (abc_add_live w ha hb na sum) (within_trans w cj jh)) ⟨u,hu,uu⟩

/-- One common gap gives the same conclusion at all cutoffs for
    the given index. The maximizing output can depend on the index. -/
theorem abc_return_all (w : rw_marked Q e o f M D P)
    (uniform : AbcUniform Q e o) : AbcReturnAll Q e o := by
  intro k hk nk
  obtain ⟨u,hu,nu,all⟩ := (abc_column_identify w).mp uniform k hk nk
  obtain ⟨n,ret,best⟩ := abc_return_parts w hu nu
  refine ⟨n,ret,?_⟩
  intro h _ x g first gcd
  refine best x g first.1 ((first.2.2 u hu).mp ((abc_first_motion w hu).mpr ?_)) gcd
  intro i m hi out c hc _ hit
  have copy := hit
  obtain ⟨_,_,_,_,_,_,_,ha,hb,na,_,sum,_⟩ := copy
  exact all i m hi out c hc (abc_add_live w ha hb na sum) hit

/-- At index k a ceiling for the selected heights lets one full
    return meet every selected image met by any other return. -/
theorem abc_return_selected (w : rw_marked Q e o f M D P)
    (uniform : AbcUniform Q e o) : AbcReturnSelected Q e o := by
  intro k hk nk
  obtain ⟨h,hh,_,all⟩ := abc_uniform_tail w uniform k hk nk
  obtain ⟨n,ret,tests⟩ := abc_return_prefix w hh
  refine ⟨n,ret,?_⟩
  intro c m hit out cm
  obtain ⟨a,b,l,r,j,x,y,point,kj,ck,rj,yx⟩ := (abc_common_height w).mp hit
  obtain ⟨hc,nc,_⟩ := abc_positive w point
  exact (tests c hc nc (all a b c l r j x y point kj ck rj yx)).mpr
    ((abc_return_root w).mpr ⟨m,out,cm⟩)

#print axioms AbcReturnMaximum
#print axioms AbcReturnAll
#print axioms AbcReturnSelected
#print axioms abc_return_finite
#print axioms abc_return_all
#print axioms abc_return_selected
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
