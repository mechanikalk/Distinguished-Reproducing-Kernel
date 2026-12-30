import OPCubicLower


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


/-- Near any fixed cubic comparison there is an odd multiplier
    strictly between 8 and 2K. The gap from the double reading
    to its multiple of the prime cube is positive and smaller
    than the cube even after any prescribed positive scaling. -/
theorem op_cubic_far {K H : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hK : rc_count Q e o K) (hH : rc_count Q e o H) (nH : ¬ SameRow Q H o) :
    ∃ N, rc_count Q e o N ∧
      ∀ n c s p a b x, DivisorRead Q e o n c s →
        (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s → Smaller Q e o N n →
        CountPrime Q e o p → CountDvd Q e o p n → am_mul Q e o p p a →
        am_mul Q e o p a b → am_mul Q e o K b x → Within Q e o n x →
        ∃ u y z i j k v, rc_count Q e o u ∧ (¬ CountDvd Q e o d u) ∧
          IntrinsicSum Q l l y ∧ Smaller Q e o y u ∧ IntrinsicSum Q K K z ∧ Smaller Q e o u z ∧
          IntrinsicSum Q n n i ∧ am_mul Q e o u b j ∧ rc_count Q e o k ∧
          (¬ SameRow Q k o) ∧ IntrinsicSum Q i k j ∧ am_mul Q e o H k v ∧ Smaller Q e o v b := by
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  obtain ⟨f',five⟩ := (an_group w).reversible.toProbeSum.total t d
  obtain ⟨W',hW',kw'⟩ := cd_mul w hK hd
  obtain ⟨J',hJ',wj'⟩ := cd_mul w hW' hd
  obtain ⟨L',hL',hj'⟩ := cd_mul w hH hJ'
  obtain ⟨N,M',hN,dh,far⟩ := op_mixed_far w two three four hK hL'
  refine ⟨N,hN,?_⟩
  intro n c s p a b x read odd perfect big hp pn pp pa kx nx
  obtain ⟨m,q,r,k,A,F,B,R,j,i,L,u,g,Z,W,J,_,pm,_,pe,hr,_,pow,power,bp,mk,_,_,
    ar,_,base,hu,_,ou,kw,wj,uj,_,rr,qu,_,_,_,lr,_⟩ :=
    far n c s p a b x read odd perfect big hp pn pp pa kx nx
  have nk : ¬ SameRow Q k o := fun ko => read_no_back w mk
    ⟨M',count_add w hL' hL' dh,an_swap w ((rc_add_zero w ko).mpr am_refl)⟩
  have nu : ¬ SameRow Q u o := fun uo => ou (cd_zero w hd uo)
  have eq := am_congr w wj wj' (am_congr w kw kw' am_refl am_refl) am_refl
  obtain ⟨v,hv,_,uv⟩ := uj
  have uj' : Within Q e o u J' := ⟨v,hv,(ag_rows w am_refl am_refl eq).mp uv⟩
  obtain ⟨C,hC,hc⟩ := cd_mul w hH hu
  have cr := within_trans w (op_within_mul w hH uj' hc hj') lr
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
  obtain ⟨y,z,ll,yu,kk,uz⟩ :=
    op_cubic_lower w two hb nb hK (count_read_counts w read.2).1 hu ou kx nx hl lb vn nn ub hD nD ij db
  exact ⟨u,y,z,I,J0,D',V,hu,ou,ll,yu,kk,uz,nn,ub,hD,nD,ij,hv',vb⟩

#print axioms op_cubic_far
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
