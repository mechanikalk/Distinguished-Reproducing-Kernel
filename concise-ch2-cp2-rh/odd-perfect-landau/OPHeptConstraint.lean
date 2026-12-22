import OPHeptExact

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f f' a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Once the complement returns freely, the mixed reading contains
    a single copy of r. Its length E must match the correction
    from the predecessor of q and the multiplier F. -/
theorem op_hept_constraint {F E : X} (w : rw_marked Q e o f M D P)
    (hf : CountPrime Q e o F) (he : CountPrime Q e o E) (le : IntrinsicSum Q l e E)
    (hr : CountPrime Q e o r) (rf : ¬ SameRow Q r F) (re : ¬ SameRow Q r E)
    (rr : am_mul Q e o r r p)
    (hg : rc_count Q e o g) (rg : CountDvd Q e o r g) (eg : IntrinsicSum Q e g x)
    (hs : rc_count Q e o s) (se : CongruentCount Q e o r s e)
    (rs : am_mul Q e o r s a) (gg : IntrinsicSum Q g g a)
    (xe : CongruentCount Q e o r x e) (nx : ¬ CongruentCount Q e o p x e)
    (hq : CountPrime Q e o q)
    (full : rpow_at Q e o q l y) (scan : DivisorRead Q e o y i c)
    (rh : rpow_at Q e o r h b) (fb : am_mul Q e o F b c) (rv : CountDvd Q e o r c)
    (hm : rc_count Q e o m) (ym : am_mul Q e o y m x)
    (back : OPFreePeriod Q e o r p m) :
    am_mul Q e o F r c ∧ ∃ H V U Z, rc_count Q e o H ∧ IntrinsicSum Q H e q ∧
      am_mul Q e o F H V ∧ am_mul Q e o l V U ∧ IntrinsicSum Q U U Z ∧
      CongruentCount Q e o r E Z := by
  have hb := op_period_power_count w hr.1 rh
  have ne : ¬ SameRow Q b e := by
    intro be
    have cf := am_congr w fb (am_one_right w (cd_axis w hf.1)) am_refl be
    exact op_distinct_free w hf hr (fun fr => rf (am_rev fr)) (cd_move w rv am_refl cf)
  have br : SameRow Q b r := by
    refine (op_pure_twice w hr rh rr hb (cd_self w hb) ne).resolve_right ?_
    intro pb
    have pc := cd_trans w pb (show CountDvd Q e o b c from ⟨F,hf.1,aq_comm w fb (cd_axis w hb)⟩)
    have first := op_quint_power w he le hr re rr hq full scan pc
    exact nx (op_free_lift w hr rr (count_add w (count_one w) hg eg) xe
      (op_period_pair w hr (count_mul w hr.1 hr.1 rr) (aq_live w rr hr.2.1 hr.2.1) ym first back))
  have fr := am_move w fb am_refl br am_refl
  obtain ⟨h',hh,he'⟩ := (rc_cases hq.1).resolve_left hq.2.1
  obtain ⟨j,hj,fh⟩ := cd_mul w hf.1 hh
  obtain ⟨k,_,rj⟩ := cd_mul w hr.1 hj
  have hb' := aq_comm w (am_compose w (aq_comm w fr (cd_axis w hr.1)) fh rj) (cd_axis w hh)
  obtain ⟨n,_,qy⟩ := cd_mul w hq.1 (op_period_power_count w hq.1 full)
  have eu := an_swap w (op_geometric w hq full scan he' qy hb')
  obtain ⟨u,_,lj⟩ := cd_mul w (rpow_count full) hj
  obtain ⟨z,uu⟩ := (an_group w).reversible.toProbeSum.total u u
  exact ⟨fr,h',j,u,z,hh,he',fh,lj,uu,op_quint_correction w hr rr hg rg eg hs se rs gg
    hq.1 full (rpow_succ full le qy) hj rj eu lj uu hm ym back⟩

#print axioms op_hept_constraint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
