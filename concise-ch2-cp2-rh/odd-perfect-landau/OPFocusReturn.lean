import OPFocusRest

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


/-- Threshold first, then every prime close to the cubic bound.
    For any prescribed height h the supplying power has exponent
    above h, prime length and sum p. The bounded residual multiplier
    is the same in both readings of the complementary factor. -/
theorem op_focus_return {K : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hK : rc_count Q e o K) (hh : rc_count Q e o h) :
    ∃ N W J H, rc_count Q e o N ∧ am_mul Q e o K d W ∧ am_mul Q e o W d J ∧
      Smaller Q e o h H ∧ ∀ n c s p a y x, DivisorRead Q e o n c s →
        (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s → Smaller Q e o N n →
        CountPrime Q e o p → CountDvd Q e o p n → am_mul Q e o p p a →
        am_mul Q e o p a y → am_mul Q e o K y x → Within Q e o n x →
        ∃ m q r k A f' b R j i L u g C c' U z, rc_count Q e o m ∧ am_mul Q e o p m n ∧
          (¬ CountDvd Q e o p m) ∧ IntrinsicSum Q p e q ∧ CountPrime Q e o r ∧
          CountDvd Q e o r m ∧ rpow_at Q e o r k A ∧ DivisorRead Q e o A f' b ∧
          SameRow Q b p ∧ Smaller Q e o h k ∧ IntrinsicSum Q k e L ∧ CountPrime Q e o L ∧
          am_mul Q e o A R m ∧ (¬ CountDvd Q e o r R) ∧ DivisorRead Q e o R j i ∧
          rc_count Q e o u ∧ (¬ SameRow Q u e) ∧ (¬ CountDvd Q e o d u) ∧
          Smaller Q e o u J ∧ am_mul Q e o A u i ∧ IntrinsicSum Q R R g ∧ am_mul Q e o q u g ∧
          CountDvd Q e o C R ∧ DivisorRead Q e o C c' U ∧ rpow_at Q e o r z U ∧
          OPFocusRows Q e o d r C H := by
  have hd := rc_succ (count_one w) two
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨w',hw,kw⟩ := cd_mul w hK hd
  obtain ⟨j',hj,wj⟩ := cd_mul w hw hd
  obtain ⟨V,hV,jj⟩ := cd_mul w hj hj
  obtain ⟨Z,hv⟩ := plus h V
  obtain ⟨G,zj⟩ := plus Z j'
  have hZ := count_add w hh hV hv
  have hG := count_add w hZ hj zj
  obtain ⟨N,W,J,H,hN,kd,wd,ge,all⟩ := op_focus_many w two three four hK hG
  have hW := count_mul w hK hd kd
  have eq := am_congr w wj wd (am_congr w kw kd am_refl am_refl) am_refl
  have ZJ := (ag_rows w am_refl eq am_refl).mp zj
  have JJ := am_move w jj eq eq am_refl
  have hH := op_limit_strict w hh (rc_succ hG ge)
    (within_trans w ⟨V,hV,hv⟩ ⟨j',hj,zj⟩) ⟨e,count_one w,am_one_live w,ge⟩
  refine ⟨N,W,J,H,hN,kd,wd,hH,?_⟩
  intro n c s p a y x read odd perfect high hp pn pp pa ky nx
  obtain ⟨m,q,v,_,_,z,hm,pm,free,pe,_,_,mm,qv,focus⟩ :=
    all n c s p a y x read odd perfect high hp pn pp pa ky nx
  obtain ⟨r,k,A,f',b,R,j,i,L,C,c',U,y',hr,rm,pow,power,bp,ar,miss,base,iv,zk,ke,hl,
    cr,scan,ru,rows,F,wp,vf⟩ := op_focus_exact w two hW wd JJ hZ ⟨h,hh,an_swap w hv⟩ ZJ ge hp focus
  have mn : CountDvd Q e o m n := ⟨p,hp.1,aq_comm w pm (cd_axis w hm)⟩
  have rn : CountDvd Q e o R n := cd_trans w
    ⟨A,(count_read_counts w power.2).1,aq_comm w ar (cd_axis w (count_read_counts w base.2).1)⟩ mn
  have om := fun dm => odd (cd_trans w dm mn)
  obtain ⟨u,g,hu,ne,ou,uj,au,rr,qu⟩ :=
    op_focus_rest w two three four hW wd wp vf hp (fun dp => odd (cd_trans w dp pn)) pe
      hr (fun dr => om (cd_trans w dr rm)) pow power bp base iv (fun dd => odd (cd_trans w dd rn))
      ar qv mm
  exact ⟨m,q,r,k,A,f',b,R,j,i,L,u,g,C,c',U,y',hm,pm,free,pe,hr,rm,pow,power,bp,
    op_limit_strict w hh (rpow_count pow) ⟨V,hV,hv⟩ zk,ke,hl,ar,miss,base,
    hu,ne,ou,uj,au,rr,qu,cr,scan,ru,rows⟩

#print axioms op_focus_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
