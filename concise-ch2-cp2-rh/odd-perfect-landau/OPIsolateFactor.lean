import OPIsolateFactorGap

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

/-- Move the comparison past one odd prime power. The new input
    coefficient contains four, while the new weighted divisor
    reading still misses four. Both readings use the same gap. -/
theorem op_isolate_factor {c' : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e c') (four : IntrinsicSum Q c' e l)
    (hp : CountPrime Q e o p) (odd : ¬ CountDvd Q e o d p)
    (pow : rpow_at Q e o p k a) (power : DivisorRead Q e o a i b)
    (hm : rc_count Q e o m) (ht : rc_count Q e o t)
    (am : am_mul Q e o a m n) (bt : am_mul Q e o b t s)
    (hu : rc_count Q e o u) (du : CountDvd Q e o d u)
    (hv : rc_count Q e o v) (_nv : ¬ SameRow Q v o)
    (un : am_mul Q e o u n r) (vs : am_mul Q e o v s z) (miss : ¬ CountDvd Q e o l z)
    (hg : rc_count Q e o g) (rg : IntrinsicSum Q r g z)
    (hh : rc_count Q e o h) (he : IntrinsicSum Q h e p) :
    ∃ U V R Z G y j T, am_mul Q e o u h U ∧ am_mul Q e o v p V ∧ CountDvd Q e o l U ∧
      am_mul Q e o U m R ∧ am_mul Q e o V t Z ∧ (¬ CountDvd Q e o l Z) ∧
      rc_count Q e o G ∧ IntrinsicSum Q R G Z ∧ am_mul Q e o a G y ∧
      am_mul Q e o h g j ∧ am_mul Q e o v t T ∧ IntrinsicSum Q j T y := by
  obtain ⟨U,hU,uh⟩ := cd_mul w hu hh
  obtain ⟨V,hV,vp⟩ := cd_mul w hv hp.1
  obtain ⟨R,_,um⟩ := cd_mul w hU hm
  obtain ⟨Z,_,vt'⟩ := cd_mul w hV ht
  obtain ⟨j,hj,hg'⟩ := cd_mul w hh hg
  obtain ⟨T,hT,vt⟩ := cd_mul w hv ht
  obtain ⟨y,jt⟩ := (an_group w).reversible.toProbeSum.total j T
  obtain ⟨G,hG,RG,aG⟩ :=
    op_isolate_factor_gap w hp pow power hm ht am bt hu hv un vs hg rg hh he uh vp um vt' hg' vt jt
  have hd := rc_succ (count_one w) two
  have nd := roc_live w (count_one w) two
  have dd := op_four w two three four
  obtain ⟨x,q,hx,dx,qe⟩ := (count_class_quotient w hd nd (count_one w)
    (show Smaller Q e o e d from ⟨e,count_one w,am_one_live w,two⟩)).mp (op_odd w two hp.1 odd)
  have dh : CountDvd Q e o d h := ⟨x,hx,am_move w dx am_refl am_refl (rc_injective w qe he am_refl)⟩
  refine ⟨U,V,R,Z,G,y,j,T,uh,vp,op_pair_dvd w hd hh du dh dd uh,um,vt',?_,hG,RG,aG,hg',vt,jt⟩
  intro lz
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have pd : CountPrime Q e o d := ⟨hd,nd,fun de => am_one_live w
    (rc_injective w two (zero e).1 de),fun _ _ hr hs => factor_two w hr hs two⟩
  have square := rpow_succ (rpow_one w (cd_axis w hd)) two dd
  have pt := op_reassociate w (aq_comm w vp (cd_axis w hp.1)) vt vt'
  have lT := op_power_cancel w pd square hp.1 hT odd pt lz
  exact miss (cd_trans w lT ⟨b,(count_read_counts w power.2).2.2,
    am_compose w vt (aq_comm w bt (cd_axis w ht)) vs⟩)

#print axioms op_isolate_factor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
