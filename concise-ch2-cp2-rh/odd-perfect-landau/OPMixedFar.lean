import OPMixedRows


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


/-- Each prime of R has a full power with a forced contribution.
    Smaller powers need not have their sums dividing the whole
    sum, so their bounds use comparison of the two scans. -/
def OPMixedRows (Q : X → X → Prop) (e o r k A u R h m : X) : Prop :=
  ∀ q, CountPrime Q e o q → CountDvd Q e o q R →
    ∃ j Y l b x B g y W, CountMultiplicity Q e o q R j ∧ rpow_at Q e o q j Y ∧
      DivisorRead Q e o Y l b ∧ CountMultiplicity Q e o r b x ∧
      rpow_at Q e o r x B ∧ rc_count Q e o g ∧ (¬ CountDvd Q e o r g) ∧
      am_mul Q e o g B b ∧ CountDvd Q e o g u ∧ am_mul Q e o m x y ∧
      Within Q e o y k ∧ rpow_at Q e o b h W ∧ Smaller Q e o W A ∧
      ∀ j' Y' l' b' W', rpow_at Q e o q j' Y' → CountDvd Q e o Y' R →
        DivisorRead Q e o Y' l' b' → rpow_at Q e o b' h W' → Smaller Q e o W' A

/-- Near the cubic comparison, the sum of every prime power
    in the residual factor has h-th power strictly below A.
    Fix K and h before the threshold and the odd perfect count. -/
theorem op_mixed_far {K : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hK : rc_count Q e o K) (hh : rc_count Q e o h) :
    ∃ N M', rc_count Q e o N ∧ IntrinsicSum Q h h M' ∧
      ∀ n c s p a y x, DivisorRead Q e o n c s →
        (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s → Smaller Q e o N n →
        CountPrime Q e o p → CountDvd Q e o p n → am_mul Q e o p p a →
        am_mul Q e o p a y → am_mul Q e o K y x → Within Q e o n x →
        ∃ m q r k A f' b R j i L u g Z W J, rc_count Q e o m ∧ am_mul Q e o p m n ∧
          (¬ CountDvd Q e o p m) ∧ IntrinsicSum Q p e q ∧ CountPrime Q e o r ∧
          CountDvd Q e o r m ∧ rpow_at Q e o r k A ∧ DivisorRead Q e o A f' b ∧
          SameRow Q b p ∧ Smaller Q e o M' k ∧ IntrinsicSum Q k e L ∧ CountPrime Q e o L ∧
          am_mul Q e o A R m ∧ (¬ CountDvd Q e o r R) ∧ DivisorRead Q e o R j i ∧
          rc_count Q e o u ∧ (¬ SameRow Q u e) ∧ (¬ CountDvd Q e o d u) ∧
          am_mul Q e o K d W ∧ am_mul Q e o W d J ∧ Smaller Q e o u J ∧
          am_mul Q e o A u i ∧ IntrinsicSum Q R R g ∧ am_mul Q e o q u g ∧
          rc_count Q e o Z ∧ am_mul Q e o u Z R ∧ IntrinsicSum Q Z Z q ∧
          Within Q e o h r ∧ OPMixedRows Q e o r k A u R h M' := by
  have add := (an_group w).reversible.toProbeSum.total
  have hd := rc_succ (count_one w) two
  obtain ⟨M',dh⟩ := add h h
  have hM := count_add w hh hh dh
  obtain ⟨D',me⟩ := add M' e
  obtain ⟨I',de⟩ := add D' e
  obtain ⟨E',ie⟩ := add I' e
  obtain ⟨J',hJ',em⟩ := cd_mul w (rc_succ (rc_succ (rc_succ hM me) de) ie) hM
  obtain ⟨T,tj⟩ := add t J'
  obtain ⟨F,hF,mt⟩ := cd_mul w hM (count_add w (rc_succ hd three) hJ' tj)
  obtain ⟨W',hW',kw'⟩ := cd_mul w hK hd
  obtain ⟨J0,hJ0,wj'⟩ := cd_mul w hW' hd
  obtain ⟨J1,jj⟩ := add J0 J0
  have hJ1 := count_add w hJ0 hJ0 jj
  obtain ⟨J2,jj'⟩ := add J1 J1
  have hJ2 := count_add w hJ1 hJ1 jj'
  obtain ⟨S,mf⟩ := add M' F
  have hS := count_add w hM hF mf
  obtain ⟨B,sj⟩ := add S J2
  have hB := count_add w hS hJ2 sj
  obtain ⟨N,W,J,H,E,I,hN,kw,wj,be,_,eh,far⟩ := op_orbit_far w two three four hK hB
  have hE := rc_succ hB be
  have nH : ¬ SameRow Q H o := fun ho =>
    read_no_back w eh ⟨E,hE,an_swap w ((rc_add_zero w ho).mpr am_refl)⟩
  refine ⟨N,M',hN,dh,?_⟩
  intro n c s p a y x read odd perfect big hp pn pp pa ky nx
  obtain ⟨m,q,r,k,A,f',b,R,j,i,L,u,g,C,c',U,z,Z,hm,pm,free,pe,hr,rm,pow,power,bp,bk,ke,hL,
    ar,miss,base,hu,ne,ou,uj,au,rr,qu,_,_,_,rows,hZ,uz,zz,_,long⟩ :=
    far n c s p a y x read odd perfect big hp pn pp pa ky nx
  have op' := fun dp => odd (cd_trans w dp pn)
  obtain ⟨_,G,_,_,_,hg,eg,dg⟩ := op_orbit_base w two hr hp op' hu pe rr qu rows nH
  have plus := (ag_rows w (am_rev bp) am_refl am_refl).mp pe
  obtain ⟨a',_,_,_,_,_,l',_,ha,le,_,_,_,_,_,_,_,_,_,hl,_,la,el⟩ := long
  have na : ¬ SameRow Q a' o := fun ao =>
    hr.2.2.1 (am_rev ((rc_add_zero w ao).mp (an_swap w le)))
  obtain ⟨v,hv,_,ev⟩ := el
  have er := within_trans w ⟨v,hv,ev⟩
    (within_trans w (divisor_within w hl.1 na la) ⟨e,count_one w,le⟩)
  have br := within_trans w ⟨e,count_one w,be⟩ er
  have jr := within_trans w ⟨S,hS,an_swap w sj⟩ br
  have low := within_trans w ⟨h,hh,dh⟩ (within_trans w ⟨F,hF,mf⟩
    (within_trans w ⟨J2,hJ2,sj⟩ br))
  have eq := am_congr w wj wj' (am_congr w kw kw' am_refl am_refl) am_refl
  obtain ⟨v',hv',_,uv⟩ := id uj
  have uj' : Within Q e o u J0 := ⟨v',hv',(ag_rows w am_refl am_refl eq).mp uv⟩
  obtain ⟨U',uu⟩ := add u u
  obtain ⟨V,ll⟩ := add U' U'
  have ul := op_limit_add w uj' uj' uu jj
  have vr := within_trans w (op_limit_add w ul ul ll jj') jr
  have nu : ¬ SameRow Q u o := fun uo => ou (cd_zero w hd uo)
  have sk := op_limit_strict w hS (rpow_count pow) ⟨J2,hJ2,sj⟩ bk
  have mk := op_limit_strict w hM (rpow_count pow) ⟨F,hF,mf⟩ sk
  obtain ⟨a'',ha'',_,sa⟩ := sk
  have fk := within_trans w ⟨M',hM,an_swap w mf⟩ ⟨a'',ha'',sa⟩
  refine ⟨m,q,r,k,A,f',b,R,j,i,L,u,g,Z,W,J,hm,pm,free,pe,hr,rm,pow,power,bp,mk,ke,hL,
    ar,miss,base,hu,ne,ou,kw,wj,uj,au,rr,qu,hZ,uz,zz,low,?_⟩
  intro q' hq hit
  exact op_mixed_rows w two three hr hg eg dg pow power plus zz hu nu hZ uz uu ll vr
    base au hh dh mk hM me de ie em tj mt fk hq hit

#print axioms OPMixedRows
#print axioms op_mixed_far
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
