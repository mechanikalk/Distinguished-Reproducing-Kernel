import AbcParcelLimit
import AbcParcelUnique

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

variable {F H J I : X}

/-- The single next label after division by the width. The comparison
    against the power of that label is absent from the definition. -/
def AbcParcelFront (Q : X → X → Prop) (e o F s a b k : X) : Prop :=
  rc_count Q e o k ∧ (¬ SameRow Q k o) ∧
    ∃ r t H J v i l, AbcRadical Q e o s r ∧ CountLength Q e o r t ∧
      rpow_at Q e o F t H ∧ CountDivision Q e o H s J v ∧
      IntrinsicSum Q J e i ∧ IntrinsicSum Q k e l ∧ AbcSmoothEntry Q e o s k l a b i

def AbcParcelAbsent (Q : X → X → Prop) (e o F : X) : Prop :=
  ∀ k, rc_count Q e o k → (¬ SameRow Q k o) →
    ∃ T, rc_count Q e o T ∧ (¬ SameRow Q T o) ∧
      ∀ s a b, rc_count Q e o s → Smaller Q e o T s → ¬ AbcParcelFront Q e o F s a b k

/-- Every label beyond the quotient supplies that first omitted label
    at the same sum, support parameter and exponent. -/
theorem abc_parcel_front (w : rw_marked Q e o f M D P)
    (hs : rc_count Q e o s) (hk : rc_count Q e o k)
    (nk : ¬ SameRow Q k o) (kl : IntrinsicSum Q k e l)
    (rad : AbcRadical Q e o s r) (len : CountLength Q e o r t)
    (Ft : rpow_at Q e o F t H) (div : CountDivision Q e o H s J v)
    (hit : AbcSmoothEntry Q e o s k l a b j) (Jj : Smaller Q e o J j) :
    AbcParcelFront Q e o F s a b k := by
  obtain ⟨sa,sb,cop,hj,_,c,x,y,z,p,sum,sc,ck,sk,sl,jy,px,xz⟩ := hit
  obtain ⟨i,Ji⟩ := (an_group w).reversible.toProbeSum.total J e
  have hi := rc_succ div.1 Ji
  have hy := abc_power_count w hs sk
  obtain ⟨u,hu,iy⟩ := cd_mul w hi hy
  have up := abc_mul_mono w hi hy (abc_occurrence_succ w Jj Ji) (abc_within_self w y) iy jy
  exact ⟨hk,nk,r,t,H,J,v,i,l,rad,len,Ft,div,Ji,kl,sa,sb,cop,hi,roc_live w div.1 Ji,
    c,x,y,z,u,sum,sc,ck,sk,sl,iy,abc_smooth_above w hu (abc_power_count w sc.1 ck) up px,xz⟩

/-- At each fixed exponent, the first omitted label eventually forces
    the upper power comparison to fail at the next exponent. -/
theorem abc_parcel_eventual (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hF : rc_count Q e o F) (nF : ¬ SameRow Q F o)
    (hk : rc_count Q e o k) :
    ∃ T, rc_count Q e o T ∧ (¬ SameRow Q T o) ∧
      ∀ s a b, rc_count Q e o s → Smaller Q e o T s →
        AbcParcelFront Q e o F s a b k → AbcParcelLast Q e o s a b k := by
  obtain ⟨L,kL⟩ := (an_group w).reversible.toProbeSum.total k e
  obtain ⟨T,hT,nT,lim⟩ := abc_parcel_limit w two hF nF hk kL
  refine ⟨T,hT,nT,?_⟩
  rintro s a b hs Ts ⟨_,nk,r,t,H,J,v,i,l,rad,len,Ft,div,Ji,kl,hit⟩
  have keep := Ts
  obtain ⟨g,hg,_,Tg⟩ := keep
  have ns := abc_add_live w hT hg nT Tg
  obtain ⟨nJ,strict⟩ := lim s r t H J v hs ns Ts rad len Ft div
  obtain ⟨x,sk,hx,_⟩ := abc_power w hs ns hk
  obtain ⟨z,JL,hz,_⟩ := abc_power w div.1 nJ (rc_succ hk kL)
  have hi := rc_succ div.1 Ji
  obtain ⟨u,il,hu,_⟩ := abc_power w hi (roc_live w div.1 Ji) (rc_succ hk kl)
  have Jl := rpow_move w JL am_refl ((an_group w).single kL kl) am_refl
  have zu := abc_power_mono w div.1 hi ⟨e,count_one w,Ji⟩ Jl il
  exact ⟨hk,nk,l,i,x,u,kl,hit,sk,il,(abc_order w hu hx).resolve_left fun ux =>
    read_no_back w (strict x z sk JL) (within_trans w zu ux)⟩

#print axioms AbcParcelFront
#print axioms AbcParcelAbsent
#print axioms abc_parcel_front
#print axioms abc_parcel_eventual
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
