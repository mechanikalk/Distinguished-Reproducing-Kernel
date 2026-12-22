import OPRaiseCycle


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


/-- Retain both divisor readings on the very same multiplier as
    the small gap. This lets us impose further exclusions on u. -/
theorem op_raise_select {K H T' I' N' : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hK : rc_count Q e o K) (hH : rc_count Q e o H) (nH : ¬ SameRow Q H o)
    (ht' : rc_count Q e o T') (tt : am_mul Q e o t t N') (nd : IntrinsicSum Q N' d I') :
    ∃ N, rc_count Q e o N ∧
      ∀ n c s p a b x, DivisorRead Q e o n c s →
        (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s → Smaller Q e o N n →
        CountPrime Q e o p → CountDvd Q e o p n → am_mul Q e o p p a →
        am_mul Q e o p a b → am_mul Q e o K b x → Within Q e o n x →
        ∃ u z i j k v r J A c' s' Z q R g W, rc_count Q e o u ∧ (¬ CountDvd Q e o d u) ∧
          Within Q e o I' u ∧ IntrinsicSum Q K K z ∧ Smaller Q e o u z ∧
          IntrinsicSum Q n n i ∧ am_mul Q e o u b j ∧ rc_count Q e o k ∧
          (¬ SameRow Q k o) ∧ IntrinsicSum Q i k j ∧ am_mul Q e o H k v ∧ Smaller Q e o v b ∧
          CountPrime Q e o r ∧ Within Q e o T' r ∧ rpow_at Q e o r J A ∧
          DivisorRead Q e o A c' s' ∧ SameRow Q s' p ∧ rc_count Q e o Z ∧
          IntrinsicSum Q Z Z q ∧ IntrinsicSum Q p e q ∧ am_mul Q e o u Z R ∧
          DivisorRead Q e o R g W ∧ am_mul Q e o u A W ∧ (¬ CountDvd Q e o d R) := by
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  obtain ⟨f',five⟩ := (an_group w).reversible.toProbeSum.total t d
  obtain ⟨W',hW',kw'⟩ := cd_mul w hK hd
  obtain ⟨J',hJ',wj'⟩ := cd_mul w hW' hd
  obtain ⟨L',hL',hj'⟩ := cd_mul w hH hJ'
  obtain ⟨B',tl⟩ := (an_group w).reversible.toProbeSum.total T' L'
  have hb' := count_add w ht' hL' tl
  obtain ⟨N,M',hN,dh,far⟩ := op_mixed_far w two three four hK hb'
  refine ⟨N,hN,?_⟩
  intro n c s p a b x read odd perfect big hp pn pp pa kx nx
  obtain ⟨m,q,r,k,A,F,B,R,j,i,L,u,g,Z,W,J,hm,pm,_,pe,hr,rm,pow,power,bp,mk,_,_,
    ar,miss,base,hu,_,ou,kw,wj,uj,au,rr,qu,hZ,uz,zz,br,_⟩ :=
    far n c s p a b x read odd perfect big hp pn pp pa kx nx
  have nk : ¬ SameRow Q k o := fun ko => read_no_back w mk
    ⟨M',count_add w hb' hb' dh,an_swap w ((rc_add_zero w ko).mpr am_refl)⟩
  have nu : ¬ SameRow Q u o := fun uo => ou (cd_zero w hd uo)
  have eq := am_congr w wj wj' (am_congr w kw kw' am_refl am_refl) am_refl
  obtain ⟨v,hv,_,uv⟩ := uj
  have uj' : Within Q e o u J' := ⟨v,hv,(ag_rows w am_refl am_refl eq).mp uv⟩
  obtain ⟨C,hC,hc⟩ := cd_mul w hH hu
  have cr := within_trans w (op_within_mul w hH uj' hc hj') (within_trans w ⟨T',ht',an_swap w tl⟩ br)
  have hA := (count_read_counts w power.2).1
  obtain ⟨X',_,aq⟩ := cd_mul w hA (rc_succ hp.1 pe)
  obtain ⟨Y,T,hY,nY,xy,cy,ta⟩ := op_cubic_gap w hr pow nk power bp hp pe hC cr pp aq
  obtain ⟨I,J0,D',V,nn,ub,hD,nD,ij,hv',vb⟩ :=
    op_cubic_product w hp hA (count_read_counts w base.2).1 hu nu hH pm ar rr qu aq pp pa
      hY nY xy hc cy ta
  have hb := count_mul w hp.1 (count_mul w hp.1 hp.1 pp) pa
  have nb := aq_live w pa hp.2.1 (aq_live w pp hp.2.1 hp.2.1)
  have db := op_limit_strict w hD hb (op_isolate_gap w hH nH hD hv') vb
  obtain ⟨v',_,lb⟩ := cd_mul w hl hb
  have vn := op_quad_cube w two three four five read odd perfect hp pn pp
    (aq_comm w pa (cd_axis w (count_mul w hp.1 hp.1 pp))) lb
  obtain ⟨y,z,ll,yu,kk,top⟩ :=
    op_cubic_lower w two hb nb hK (count_read_counts w read.2).1 hu ou kx nx hl lb vn nn ub hD nD ij db
  have mn : CountDvd Q e o m n := ⟨p,hp.1,aq_comm w pm (cd_axis w hm)⟩
  have dr : ¬ CountDvd Q e o d r := fun hit => odd (cd_trans w (cd_trans w hit rm) mn)
  have om : ¬ CountDvd Q e o d R := fun hit => odd (cd_trans w (cd_trans w hit
    ⟨A,hA,aq_comm w ar (cd_axis w (count_read_counts w base.2).1)⟩) mn)
  have low := op_raise_nine w two three four hr pow power hp bp hZ zz pe uz base au om dr
    miss hu ou ll yu tt nd
  exact ⟨u,z,I,J0,D',V,r,k,A,F,B,Z,q,R,j,i,hu,ou,low,kk,top,nn,ub,hD,nD,ij,hv',vb,hr,
    within_trans w ⟨L',hL',tl⟩ br,pow,power,bp,hZ,zz,pe,uz,base,aq_comm w au (cd_axis w hu),om⟩

#print axioms op_raise_select
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
