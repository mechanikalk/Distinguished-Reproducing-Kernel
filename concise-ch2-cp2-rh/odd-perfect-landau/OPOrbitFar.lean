import OPOrbitBase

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


/-- Fix K and the requested height before n and p. The prime
    returned by the full-power scan has a predecessor with a prime
    divisor above that height. The same residual scan supplies the
    odd-part congruence. -/
theorem op_orbit_far {K : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hK : rc_count Q e o K) (hh : rc_count Q e o h) :
    ∃ N W J H E I, rc_count Q e o N ∧ am_mul Q e o K d W ∧ am_mul Q e o W d J ∧
      IntrinsicSum Q h e E ∧ IntrinsicSum Q J E I ∧ Smaller Q e o E H ∧
      ∀ n c s p a y x, DivisorRead Q e o n c s →
        (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s → Smaller Q e o N n →
        CountPrime Q e o p → CountDvd Q e o p n → am_mul Q e o p p a →
        am_mul Q e o p a y → am_mul Q e o K y x → Within Q e o n x →
        ∃ m q r k A f' b R j i L u g C c' U z Z, rc_count Q e o m ∧ am_mul Q e o p m n ∧
          (¬ CountDvd Q e o p m) ∧ IntrinsicSum Q p e q ∧ CountPrime Q e o r ∧
          CountDvd Q e o r m ∧ rpow_at Q e o r k A ∧ DivisorRead Q e o A f' b ∧
          SameRow Q b p ∧ Smaller Q e o h k ∧ IntrinsicSum Q k e L ∧ CountPrime Q e o L ∧
          am_mul Q e o A R m ∧ (¬ CountDvd Q e o r R) ∧ DivisorRead Q e o R j i ∧
          rc_count Q e o u ∧ (¬ SameRow Q u e) ∧ (¬ CountDvd Q e o d u) ∧
          Smaller Q e o u J ∧ am_mul Q e o A u i ∧ IntrinsicSum Q R R g ∧ am_mul Q e o q u g ∧
          CountDvd Q e o C R ∧ DivisorRead Q e o C c' U ∧ rpow_at Q e o r z U ∧
          OPFocusRows Q e o d r C H ∧ rc_count Q e o Z ∧ am_mul Q e o u Z R ∧
          IntrinsicSum Q Z Z q ∧ OPResidueBound Q e o d r u R ∧ OPOrbitLarge Q e o d r C Z I E := by
  have hd := rc_succ (count_one w) two
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨E,he⟩ := plus h e
  have hE := rc_succ hh he
  obtain ⟨G,ee⟩ := plus E E
  have hG := count_add w hE hE ee
  obtain ⟨T,gg⟩ := plus G G
  obtain ⟨V,te⟩ := plus T e
  obtain ⟨B,hB,vg⟩ := cd_mul w (rc_succ (count_add w hG hG gg) te) hG
  obtain ⟨U',hU,eb⟩ := cd_mul w hE hB
  obtain ⟨W,hW,kw⟩ := cd_mul w hK hd
  obtain ⟨J,hJ,wj⟩ := cd_mul w hW hd
  obtain ⟨I,je⟩ := plus J E
  have hI := count_add w hJ hE je
  obtain ⟨F,iu⟩ := plus I U'
  have hF := count_add w hI hU iu
  obtain ⟨N,W',J',H,hN,kd,wd,fh,all⟩ := op_focus_return w two three four hK hF
  have eq := am_congr w wd wj (am_congr w kd kw am_refl am_refl) am_refl
  have ef : Within Q e o E F := within_trans w ⟨J,hJ,an_swap w je⟩ ⟨U',hU,iu⟩
  obtain ⟨v,hv,nv,fv⟩ := fh
  have hH := count_add w hF hv fv
  have high : Smaller Q e o F H := ⟨v,hv,nv,fv⟩
  have nH : ¬ SameRow Q H o := fun ho => nv (ro_proper w (roc_nonnegative w hF)
    (roc_nonnegative w hv) ((ag_rows w am_refl am_refl ho).mp fv)).2
  refine ⟨N,W,J,H,E,I,hN,kw,wj,he,je,op_limit_strict w hE hH ef high,?_⟩
  intro n c s p a y x read odd perfect big hp pn pp pa ky nx
  obtain ⟨m,q,r,k,A,f',b,R,j,i,L,u,g,C,c',U,z,hm,pm,free,pe,hr,rm,pow,power,bp,fk,ke,hl,
    ar,miss,base,hu,ne,ou,uj',au,rr,qu,cr,scan,ru,rows⟩ :=
    all n c s p a y x read odd perfect big hp pn pp pa ky nx
  have mn : CountDvd Q e o m n := ⟨p,hp.1,aq_comm w pm (cd_axis w hm)⟩
  have rn : CountDvd Q e o R n := cd_trans w
    ⟨A,(count_read_counts w power.2).1,aq_comm w ar (cd_axis w (count_read_counts w base.2).1)⟩ mn
  have op' := fun dp => odd (cd_trans w dp pn)
  have or' := fun dr => odd (cd_trans w (cd_trans w dr rm) mn)
  have gap := op_residue_exact w two hr or' pow power hp op' bp base
    (fun dd => odd (cd_trans w dd rn)) hu ne ou au pe rr qu
  obtain ⟨Z,G',hZ,uz,zz,hg,eg,dg⟩ := op_orbit_base w two hr hp op' hu pe rr qu rows nH
  obtain ⟨v',hv',nv',uv⟩ := uj'
  have uj : Smaller Q e o u J := ⟨v',hv',nv',(ag_rows w am_refl am_refl eq).mp uv⟩
  have ui := (op_bound w hI hu).resolve_left (fun iu' =>
    read_no_back w uj (within_trans w ⟨E,hE,je⟩ iu'))
  have nu : ¬ SameRow Q u o := fun uo => ou (cd_zero w hd uo)
  have be := (ag_rows w (am_rev bp) am_refl am_refl).mp pe
  have long := op_orbit_long w two hr hg eg dg pow power be zz hu nu hZ uz cr rows
    ui hI hE (roc_live w hh he) ee gg te vg eb iu high
  have hk := op_limit_strict w hh (rpow_count pow)
    (within_trans w ⟨e,count_one w,he⟩ ef) fk
  exact ⟨m,q,r,k,A,f',b,R,j,i,L,u,g,C,c',U,z,Z,hm,pm,free,pe,hr,rm,pow,power,bp,hk,ke,hl,
    ar,miss,base,hu,ne,ou,uj,au,rr,qu,cr,scan,ru,rows,hZ,uz,zz,gap,long⟩

#print axioms op_orbit_far
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
