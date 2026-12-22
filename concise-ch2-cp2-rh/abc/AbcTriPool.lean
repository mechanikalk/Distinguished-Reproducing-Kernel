import AbcTriCodes
import AbcTriFit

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

variable {B C D' H K L R U V W : X}

/-- Read two rows with one code. The low place is the label.
    The pair itself is recorded at scale L. -/
theorem abc_tri_pair (w : rw_marked Q e o f M D P)
    (hB : rc_count Q e o B) (nB : ¬ SameRow Q B o)
    (BB : am_mul Q e o B B C) (CC : IntrinsicSum Q C C D')
    (DC : IntrinsicSum Q D' C W) (WB : am_mul Q e o W B V)
    (hH : rc_count Q e o H) (HH : IntrinsicSum Q H H L)
    (each : AbcSmoothCodes Q e o B (fun x => AbcSmooth Q e o R x ∧ Within Q e o x L)) :
    AbcSmoothCodes Q e o V (fun x => ∃ K j a, am_mul Q e o L K a ∧ IntrinsicSum Q a j x ∧
      Within Q e o K H ∧ Within Q e o j H ∧ AbcTriRead Q e o R K ∧ AbcSmooth Q e o R j) := by
  obtain ⟨A,cover,read⟩ := abc_tri_codes w hB nB BB CC DC hH HH each
  obtain ⟨J,label,back⟩ := each
  have BW := aq_comm w WB (cd_axis w hB)
  refine ⟨fun x y => ∃ K j a u v t, am_mul Q e o L K a ∧ IntrinsicSum Q a j x ∧
    A K u ∧ J j v ∧ rc_count Q e o u ∧ rc_count Q e o v ∧ Smaller Q e o v B ∧
    am_mul Q e o B u t ∧ IntrinsicSum Q t v y,?_,?_⟩
  · rintro x ⟨K,j,a,LK,aj,KH,jH,pick,sj⟩
    obtain ⟨u,hu,uW,Ku⟩ := cover K ⟨pick,KH⟩
    obtain ⟨v,hv,vB,jv⟩ := label j ⟨sj,within_trans w jH ⟨H,hH,HH⟩⟩
    obtain ⟨t,ht,Bu⟩ := cd_mul w hB hu
    obtain ⟨y,tv⟩ := (an_group w).reversible.toProbeSum.total t v
    exact ⟨y,count_add w ht hv tv,abc_smooth_pack w hu uW hv vB hB BW Bu tv,
      K,j,a,u,v,t,LK,aj,Ku,jv,hu,hv,vB,Bu,tv⟩
  rintro x y i l ⟨K,j,a,u,v,t,LK,aj,Ku,jv,hu,hv,vB,Bu,tv⟩
    ⟨p,q,b,g,r,z,Lp,bq,pg,qr,hg,hr,rB,Bg,zr⟩ il
  obtain ⟨ug,vr⟩ := abc_smooth_unpack w hu hv vB hg hr rB Bu tv Bg zr il
  exact (an_group w).single ((ag_rows w (am_congr w LK Lp am_refl (read K p u g Ku pg ug))
    (back j q v r jv qr vr) am_refl).mp aj) bq

/-- A single relation codes distinct pairs for all the eligible
    residual factors i, using support R i at the ith step. -/
theorem abc_tri_pool (w : rw_marked Q e o f M D P)
    (kl : IntrinsicSum Q k e l) (hR : rc_count Q e o R)
    (hH : rc_count Q e o H) (HH : IntrinsicSum Q H H L)
    (hs : rc_count Q e o s) (sH : Within Q e o s H)
    (ss : am_mul Q e o s s z) (zs : am_mul Q e o z s u)
    (ul : rpow_at Q e o u l v) (Hk : rpow_at Q e o H k v)
    (hB : rc_count Q e o B) (nB : ¬ SameRow Q B o)
    (BB : am_mul Q e o B B C) (CC : IntrinsicSum Q C C D')
    (DC : IntrinsicSum Q D' C W) (WB : am_mul Q e o W B V) (Vs : am_mul Q e o V s U)
    (each : ∀ i t, rc_count Q e o i → (¬ SameRow Q i o) → Within Q e o i H →
      am_mul Q e o R i t →
      AbcSmoothCodes Q e o B (fun x => AbcSmooth Q e o t x ∧ Within Q e o x L)) :
    AbcSmoothCodes Q e o U (fun x => ∃ K j a, am_mul Q e o L K a ∧ IntrinsicSum Q a j x ∧
      Within Q e o K H ∧ AbcTriHit Q e o R k K j) := by
  let T := fun i x => ∃ K j a, am_mul Q e o L K a ∧ IntrinsicSum Q a j x ∧
    Within Q e o K H ∧ Within Q e o j H ∧
    ∀ t, am_mul Q e o R i t → AbcTriRead Q e o t K ∧ AbcSmooth Q e o t j
  have move : ∀ i b x, SameRow Q i b → T i x → T b x := by
    rintro i b x ib ⟨K,j,a,LK,aj,KH,jH,all⟩
    exact ⟨K,j,a,LK,aj,KH,jH,fun _ prod => all _ (am_move w prod am_refl (am_rev ib) am_refl)⟩
  have hC := count_mul w hB hB BB
  have hW := count_add w (count_add w hC hC CC) hC DC
  have localCodes : ∀ i, rc_count Q e o i → (¬ SameRow Q i o) → Within Q e o i s →
      AbcSmoothCodes Q e o V (T i) := by
    intro i hi ni is'
    obtain ⟨t,_,Ri⟩ := cd_mul w hR hi
    obtain ⟨A,cover,read⟩ := abc_tri_pair w hB nB BB CC DC WB hH HH
      (each i t hi ni (within_trans w is' sH) Ri)
    refine ⟨A,?_,read⟩
    rintro x ⟨K,j,a,LK,aj,KH,jH,all⟩
    exact cover x ⟨K,j,a,LK,aj,KH,jH,all t Ri⟩
  obtain ⟨A,cover,read⟩ := abc_quiet_pool w T move (count_mul w hW hB WB) hs Vs localCodes
  refine ⟨A,?_,read⟩
  rintro x ⟨K,j,a,LK,aj,KH,hit⟩
  obtain ⟨_,_,jH,i,hi,ni,is',all⟩ := abc_tri_fit w hit kl hR hH KH hs sH ss zs ul Hk
  exact cover x ⟨i,hi,ni,is',K,j,a,LK,aj,KH,jH,all⟩

#print axioms abc_tri_pair
#print axioms abc_tri_pool
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
