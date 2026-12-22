import OPRaiseSelect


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


/-- A common threshold for the two exclusions. The surviving odd
    multiplier is at least thirteen. Keep the same witnesses for
    any further comparison of the complementary scan. -/
theorem op_raise_far {K H T' I' N' M' : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hK : rc_count Q e o K) (hH : rc_count Q e o H) (nH : ¬ SameRow Q H o)
    (ht' : rc_count Q e o T') (tt : am_mul Q e o t t N') (nd : IntrinsicSum Q N' d I')
    (im : IntrinsicSum Q I' d M') :
    ∃ N, rc_count Q e o N ∧
      ∀ n c s p a b x, DivisorRead Q e o n c s →
        (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s → Smaller Q e o N n →
        CountPrime Q e o p → CountDvd Q e o p n → am_mul Q e o p p a →
        am_mul Q e o p a b → am_mul Q e o K b x → Within Q e o n x →
        ∃ u z i j k v r J A c' s' Z q R g W, rc_count Q e o u ∧ (¬ CountDvd Q e o d u) ∧
          Within Q e o M' u ∧ IntrinsicSum Q K K z ∧ Smaller Q e o u z ∧
          IntrinsicSum Q n n i ∧ am_mul Q e o u b j ∧ rc_count Q e o k ∧
          (¬ SameRow Q k o) ∧ IntrinsicSum Q i k j ∧ am_mul Q e o H k v ∧ Smaller Q e o v b ∧
          CountPrime Q e o r ∧ Within Q e o T' r ∧ rpow_at Q e o r J A ∧
          DivisorRead Q e o A c' s' ∧ SameRow Q s' p ∧ rc_count Q e o Z ∧
          IntrinsicSum Q Z Z q ∧ IntrinsicSum Q p e q ∧ am_mul Q e o u Z R ∧
          DivisorRead Q e o R g W ∧ am_mul Q e o u A W ∧ (¬ CountDvd Q e o d R) := by
  have plus := (an_group w).reversible.toProbeSum.total
  have hd := rc_succ (count_one w) two
  obtain ⟨E,S,W,hE,hI,le,ee,si,tp,fp,dl,oe⟩ := op_raise_eleven w two three four tt nd
  obtain ⟨T,hT,ban⟩ := op_raise_cycle w two three hE hI le ee si tp fp dl oe
  obtain ⟨B,te⟩ := plus T e
  obtain ⟨C,bc⟩ := plus B T'
  have hb := rc_succ hT te
  obtain ⟨N,hN,far⟩ := op_raise_select w two three four hK hH nH (count_add w hb ht' bc) tt nd
  refine ⟨N,hN,?_⟩
  intro n c s p a b x read odd perfect big hp pn pp pa kx nx
  obtain ⟨u,z,i,j,k,v,r,J,A,c',s',Z,q,R,g,V,hu,ou,low,kk,top,nn,ub,hD,nD,ij,hv,vb,hr,
    cr,pow,power,bp,hZ,zz,pe,uz,base,ua,om⟩ :=
    far n c s p a b x read odd perfect big hp pn pp pa kx nx
  have br := within_trans w ⟨T',ht',bc⟩ cr
  have tr := (op_bound w hr.1 hT).resolve_left fun rt =>
    read_no_back w ⟨e,count_one w,am_one_live w,te⟩ (within_trans w br rt)
  have iu := (op_bound w hu hI.1).resolve_left fun ui =>
    ban r J A c' s' p Z q R g V hr tr pow power hp bp hZ zz pe
      (am_move w uz (count_bound_antisymm w ui low) am_refl am_refl) base
      (am_move w ua (count_bound_antisymm w ui low) am_refl am_refl) om
  obtain ⟨L,ie⟩ := plus I' e
  have ev := cd_add w (show CountDvd Q e o d S from ⟨E,hE.1,(ri_double w two).mpr ee⟩)
    (cd_self w hd) (az_rotate w si two ie)
  have hL := rc_succ hI.1 ie
  have lu := (op_bound w hu hL).resolve_left fun ul =>
    ou (cd_move w ev am_refl (count_bound_antisymm w (op_many_succ w iu ie) ul))
  have mu := op_many_succ w lu (bezout_translate w two ie im)
  exact ⟨u,z,i,j,k,v,r,J,A,c',s',Z,q,R,g,V,hu,ou,mu,kk,top,nn,ub,hD,nD,ij,hv,vb,hr,
    within_trans w ⟨B,hb,an_swap w bc⟩ cr,pow,power,bp,hZ,zz,pe,uz,base,ua,om⟩

#print axioms op_raise_far
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
