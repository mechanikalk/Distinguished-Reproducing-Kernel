import AbcStageGrowth
import AbcFreshReverse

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

/-- The residue computation and growth are unconditional. The final
    comparison concerns uniformity over this one family of sums. -/
def AbcFreshLaws (Q : X → X → Prop) (e o : X) : Prop :=
  (∀ p j a z, CountPrime Q e o p → IntrinsicSum Q j e p → rc_count Q e o a →
    (¬ CountDvd Q e o p a) → rpow_at Q e o a j z → CongruentCount Q e o p z e) ∧
  ∃ d a h E N m, AbcChainBase Q e o d a h E N m ∧
    (∀ i, rc_count Q e o i → ∃ u b c v s j U B C V S t r g x y,
      AbcStage Q e o d h E N i u b c v s ∧ IntrinsicSum Q i e j ∧
      AbcStage Q e o d h E N j U B C V S ∧ am_mul Q e o c c C ∧
      AbcFresh Q e o d N i t ∧ (¬ SameRow Q t o) ∧ (¬ SameRow Q t e) ∧
      CountCoprime Q e o b t ∧ CountCoprime Q e o v t ∧ am_mul Q e o v t V ∧
      AbcRadical Q e o t r ∧ am_mul Q e o s r S ∧
      am_mul Q e o h u g ∧ Smaller Q e o g r ∧
      (∀ q, rc_count Q e o q → CountDvd Q e o q t → CongruentCount Q e o g q e) ∧
      rpow_at Q e o u i x ∧ am_mul Q e o s s y ∧ Within Q e o x y ∧
      ∀ I T R, SameRow Q i I → AbcFresh Q e o d N I T → AbcRadical Q e o T R →
        SameRow Q t T ∧ SameRow Q r R) ∧
    (AbcUniform Q e o → AbcChainBound Q e o d N) ∧
    (AbcChainBound Q e o d N ↔ AbcFreshBound Q e o d N)

theorem abc_fresh_laws (w : rw_marked Q e o f M D P) : AbcFreshLaws Q e o := by
  obtain ⟨d,a,_,two,three,_,pd,pa,_⟩ := abc_support_example w
  obtain ⟨h,hh,dd⟩ := cd_mul w pd.1 pd.1
  obtain ⟨E,_,dh⟩ := cd_mul w pd.1 hh
  obtain ⟨N,_,tt⟩ := cd_mul w pa.1 pa.1
  obtain ⟨m,_,da⟩ := cd_mul w pd.1 pa.1
  have base : AbcChainBase Q e o d a h E N m := ⟨two,three,dd,dh,tt,da⟩
  refine ⟨fun _ _ _ _ => abc_prime_return w,d,a,h,E,N,m,base,?_,?_,
    abc_chain_to_fresh w base,abc_fresh_to_chain w base⟩
  · intro i hi
    obtain ⟨j,ij⟩ := (an_group w).reversible.toProbeSum.total i e
    obtain ⟨u,b,c,v,s,stage⟩ := abc_stage_exists w base hi
    obtain ⟨U,B,C,V,S,next⟩ := abc_stage_exists w base (rc_succ hi ij)
    obtain ⟨t,r,fresh,nt,ne,odd,cop,vt,prod,rad,sr,cc,_⟩ := abc_stage_step w base stage ij next
    obtain ⟨g,hu,gr,mods⟩ := abc_stage_increment w base stage.1.1 fresh nt ne odd rad
    obtain ⟨x,_,ux,_⟩ := rpow_total w (cd_axis w (abc_power_count w pd.1 stage.1.1)) hi
    obtain ⟨y,_,ss⟩ := cd_mul w stage.2.2.1.1 stage.2.2.1.1
    refine ⟨u,b,c,v,s,j,U,B,C,V,S,t,r,g,x,y,stage,ij,next,cc,fresh,nt,ne,cop,vt,
      prod,rad,sr,hu,gr,mods,ux,ss,abc_stage_growth w base hi u b c v s stage x y ux ss,?_⟩
    intro I T R same other otherRad
    have tT := abc_fresh_unique w pd.2.1 fresh other same
    exact ⟨tT,abc_radical_unique w rad otherRad tT⟩
  intro all k hk nk
  obtain ⟨H,hH,nH,lim⟩ := all k hk nk
  exact ⟨H,hH,nH,fun _ _ b c n r _ _ point x y z => lim e b c n r x y z point⟩

#print axioms AbcFreshLaws
#print axioms abc_fresh_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
