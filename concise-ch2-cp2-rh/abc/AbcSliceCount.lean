import AbcSliceEncode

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

variable {D' T V : X}

/-- The bound is uniform in z beyond one threshold. It counts
    ordered sums and their labels, including separate labels on a sum. -/
def AbcSliceCount (Q : X → X → Prop) (e o k l s m V : X) : Prop :=
  ∀ L, rc_count Q e o L → ∃ Z, rc_count Q e o Z ∧ (¬ SameRow Q Z o) ∧
    ∀ z, rc_count Q e o z → Smaller Q e o Z z →
      ∃ G W U N Y, AbcRadical Q e o z G ∧ rc_count Q e o W ∧ (¬ SameRow Q W o) ∧
        rpow_at Q e o W m U ∧ am_mul Q e o L U N ∧ rpow_at Q e o z V Y ∧
        Smaller Q e o N Y ∧ AbcAtMost Q e o W (AbcSliceEntry Q e o k l z G s)

theorem abc_slice_count (w : rw_marked Q e o f M D P)
    (kl : IntrinsicSum Q k e l) (ll : IntrinsicSum Q l l i) (ih : IntrinsicSum Q i e h)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e T)
    (hD : rc_count Q e o D') (hDm : am_mul Q e o h D' m)
    (sD : am_mul Q e o s D' p) (pi' : IntrinsicSum Q p i v)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (hv : rc_count Q e o v) (vV : IntrinsicSum Q v e V) : AbcSliceCount Q e o k l s m V := by
  obtain ⟨K,u,q,F,H,widths,hK,hu,hq,Km,qV,FH⟩ := abc_output_widths w hm nm hv vV
  have hd := rc_succ (count_one w) two
  have hT := rc_succ hd three
  have nT := roc_live w hd three
  obtain ⟨J,Tm,hJ,_⟩ := abc_power w hT nT hm
  intro L hL
  obtain ⟨A,hA,LJ⟩ := cd_mul w hL hJ
  obtain ⟨Z,hZ,nZ,room⟩ := abc_output_ceiling w two hu hK hm hq (rc_succ hv vV)
    (roc_live w hv vV) Km qV FH hA
  refine ⟨Z,hZ,nZ,?_⟩
  intro z hz Zz
  have nz : ¬ SameRow Q z o := fun zo =>
    read_no_back w Zz ⟨Z,hZ,an_swap w ((rc_add_zero w zo).mpr am_refl)⟩
  obtain ⟨G,rz⟩ := abc_radical_exists w hz nz
  obtain ⟨B,C,W,U,N,Y,hB,eB,uB,Bq,zC,BK,hW,nW,Wm,AU,zV,NY⟩ := room z hz Zz
  obtain ⟨R,hR,WT⟩ := cd_mul w hW hT
  obtain ⟨M',_,UJ⟩ := cd_mul w (abc_power_count w hW Wm) hJ
  have LM := aq_quad w LJ am_one_left (am_one_right w (cd_axis w hL)) (aq_comm w UJ (cd_axis w hJ)) AU
  refine ⟨G,R,M',N,Y,rz,hR,aq_live w WT nW nT,(rpow_product w WT Wm Tm).mpr UJ,LM,zV,NY,?_⟩
  refine abc_slope_list w (R := AbcSliceCode Q e o z G d B m W) hR ?_ ?_
  · exact fun _ _ _ => abc_slice_encode w kl ll ih two three hD hDm sD pi' hm nm hz rz
      widths hB eB uB Bq zC BK WT
  exact fun _ _ _ _ _ _ _ _ _ _ _ => abc_slice_decode w hB hW two

#print axioms AbcSliceCount
#print axioms abc_slice_count
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
