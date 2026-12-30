import AbcSmooth

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f m d B H U W s : X}

/-- Extract x = q^d r. The remainder inherits the prime restriction
    and has multiplicities at most m. The bound x ≤ B^d lets us
    encode the predecessor of q below B alongside the code for r. -/
theorem abc_smooth_extract (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (md : IntrinsicSum Q m e d)
    (hB : rc_count Q e o B) (nB : ¬ SameRow Q B o) (Bd : rpow_at Q e o B d H)
    (hU : rc_count Q e o U)
    (digits : AbcSmoothCodes Q e o U (fun x => AbcSmooth Q e o s x ∧ AbcCap Q e o x m))
    (UB : am_mul Q e o U B W) :
    AbcSmoothCodes Q e o W (fun x => AbcSmooth Q e o s x ∧ Within Q e o x H) := by
  obtain ⟨R,encode,decode⟩ := digits
  refine ⟨fun x i => ∃ u q a r v t, rc_count Q e o u ∧ IntrinsicSum Q u e q ∧
    rpow_at Q e o q d a ∧ am_mul Q e o a r x ∧ R r v ∧ rc_count Q e o v ∧
    Smaller Q e o v U ∧ am_mul Q e o U u t ∧ IntrinsicSum Q t v i,?_,?_⟩
  · rintro x ⟨⟨hx,nx,smooth⟩,xH⟩
    obtain ⟨q,r,a,hq,nq,hr,nr,qd,ar,cap⟩ := abc_extract w hx nx hm md
    have ha := abc_power_count w hq qd
    have rx : CountDvd Q e o r x := ⟨a,ha,aq_comm w ar (cd_axis w hr)⟩
    have sr : AbcSmooth Q e o s r :=
      ⟨hr,nr,fun p hp pr => smooth p hp (cd_trans w pr rx)⟩
    obtain ⟨v,hv,vU,rv⟩ := encode r ⟨sr,cap⟩
    have aH := within_trans w (divisor_within w ha nx ⟨r,hr,ar⟩) xH
    have qB := (abc_order w hq hB).resolve_right fun Bq =>
      read_no_back w (abc_power_strict w hB nB hq nq Bq (roc_live w hm md) Bd qd) aH
    obtain ⟨u,hu,uq⟩ := (rc_cases hq).resolve_left nq
    have uB := (abc_order w hB hu).resolve_left fun Bu =>
      read_no_back w (show Smaller Q e o u q from ⟨e,count_one w,am_one_live w,uq⟩)
        (within_trans w qB Bu)
    obtain ⟨t,ht,Uu⟩ := cd_mul w hU hu
    obtain ⟨i,tv⟩ := (an_group w).reversible.toProbeSum.total t v
    exact ⟨i,count_add w ht hv tv,abc_smooth_pack w hu uB hv vU hU UB Uu tv,
      u,q,a,r,v,t,hu,uq,qd,ar,rv,hv,vU,Uu,tv⟩
  rintro x y i j ⟨u,q,a,r,v,t,hu,uq,qd,ar,rv,hv,vU,Uu,tv⟩
    ⟨u',q',a',r',v',t',hu',uq',qd',ar',rv',hv',vU',Uu',tv'⟩ ij
  obtain ⟨uu,vv⟩ := abc_smooth_unpack w hu hv vU hu' hv' vU' Uu tv Uu' tv' ij
  have qq := (an_group w).single ((ag_rows w uu am_refl am_refl).mp uq) uq'
  exact am_congr w ar ar' (rpow_congr w qd qd' qq am_refl) (decode r r' v v' rv rv' vv)

#print axioms abc_smooth_extract
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
