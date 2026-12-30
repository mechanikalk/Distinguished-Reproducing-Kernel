import ThermalPoolReports
import ThermalPoolTie
import ThermalPoolGain

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- A report on two intervals, its uniqueness among rules that keep
    only the total and fix uniform inputs, and its entropy comparison
    in the same unit. All quantities here are outputs. -/
def PoolComparison (Q : X → X → Prop) (e o u v a b : X) : Prop :=
  ∃ W T F A B, IntrinsicSum Q u v W ∧ IntrinsicSum Q a b T ∧
    ro_positive Q e o F ∧ am_mul Q e o W F T ∧
    (∀ g, am_mul Q e o W g T ↔ SameRow Q g F) ∧
    am_mul Q e o u F A ∧ am_mul Q e o v F B ∧ IntrinsicSum Q A B T ∧
    ro_less Q e o A a ∧ ro_less Q e o b B ∧
    (∀ t l h, am_mul Q e o u t l → am_mul Q e o v t h →
      ¬ (ro_less Q e o l A ∧ ro_less Q e o B h)) ∧
    (∀ c d, PoolReports Q e o u v a b c d ↔ SameRow Q c A ∧ SameRow Q d B) ∧
    (∀ c d, PoolReports Q e o u v A B c d ↔ SameRow Q c A ∧ SameRow Q d B) ∧
    (∀ R : X → X → X → X → Prop,
      (∀ a b i j m, IntrinsicSum Q a b m → IntrinsicSum Q i j m →
        ∀ c d, R a b c d ↔ R i j c d) →
      (∀ g i j, am_mul Q e o u g i → am_mul Q e o v g j →
        ∀ c d, R i j c d ↔ SameRow Q c i ∧ SameRow Q d j) →
      ∀ c d, R a b c d ↔ PoolReports Q e o u v a b c d) ∧
    ∃ i j k l x y, ro_positive Q e o i ∧ ro_positive Q e o j ∧
      ro_positive Q e o k ∧ ro_positive Q e o l ∧
      IntrinsicSum Q i j e ∧ IntrinsicSum Q k l e ∧
      am_mul Q e o T i a ∧ am_mul Q e o T j b ∧ am_mul Q e o T k A ∧ am_mul Q e o T l B ∧
      am_mul Q e o k x i ∧ am_mul Q e o j y l ∧ am_mul Q e o A x a ∧ am_mul Q e o b y B ∧
      ro_less Q e o e x ∧ ro_less Q e o e y ∧ PoolGain Q e o i j x y

/-- The strict comparison at the shared boundary supplies both
    measured ratios after normalization by the same total. -/
theorem thermal_pool_comparison (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (pu : ro_positive Q e o u) (pv : ro_positive Q e o v)
    (pa : ro_positive Q e o a) (pb : ro_positive Q e o b)
    (pp : ro_positive Q e o p) (up : am_mul Q e o u p i) (vp : am_mul Q e o v p j)
    (ia : ro_less Q e o i a) (bj : ro_less Q e o b j) :
    PoolComparison Q e o u v a b := by
  obtain ⟨W,T,F,A,B,uv,ab,pF,wf,only,uf,vf,AB,pA,pB,Aa,bB,apart⟩ :=
    thermal_pooled_masses w pu pv pa pb pp up vp ia bj
  obtain ⟨read,forced⟩ := thermal_pool_forced w pu pv ab AB uf vf
  have pt := ro_rise w pa.1 pb ab
  obtain ⟨i,j,pi,pj,ij,ti,tj,_⟩ := thermal_pool_fractions w pa pb ab
  obtain ⟨k,l,pk,pl,kl,tk,tl,_⟩ := thermal_pool_fractions w pA pB AB
  obtain ⟨x,q,r,kx,ex,cx⟩ := thermal_pool_ratio w pk pi ((ro_dilate w pt tk ti).mpr Aa)
  obtain ⟨y,s,t,jy,ey,cy⟩ := thermal_pool_ratio w pj pl ((ro_dilate w pt tj tl).mpr bB)
  obtain ⟨z,_,_,iq,jt⟩ := thermal_pool_tie w ij kl kx jy cx cy
  exact ⟨W,T,F,A,B,uv,ab,pF,wf,only,uf,vf,AB,Aa,bB,apart,read,
    fun _ _ => thermal_pool_fixed w pu pv uf vf,forced,
    i,j,k,l,x,y,pi,pj,pk,pl,ij,kl,ti,tj,tk,tl,kx,jy,
    am_compose w tk kx ti,am_compose w tj jy tl,ex,ey,
    thermal_pool_gain w k' l' pi pj cx cy iq jt ex⟩

#print axioms PoolComparison
#print axioms thermal_pool_comparison
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
