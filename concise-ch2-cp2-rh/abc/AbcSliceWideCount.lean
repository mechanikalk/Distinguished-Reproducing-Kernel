import AbcSliceWideCode
import AbcSliceIndices
import AbcSliceTake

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

variable {N f' : X}

/-- For each fixed N the bound is independent of any cap on the labels.
    The hypothesis z ≤ G^N concerns just the prime images of z. -/
def AbcSliceWideCount (Q : X → X → Prop) (e o k l N : X) : Prop :=
  ∃ Z, rc_count Q e o Z ∧ (¬ SameRow Q Z o) ∧
    ∀ z G A, rc_count Q e o z → Smaller Q e o Z z → AbcRadical Q e o z G →
      rpow_at Q e o G N A → Within Q e o z A →
      ∃ W u x y, rc_count Q e o W ∧ IntrinsicSum Q W e u ∧ rpow_at Q e o u l x ∧
        rpow_at Q e o z k y ∧ Smaller Q e o x y ∧ AbcAtMost Q e o W (AbcOutputSlice Q e o k l z)

theorem abc_slice_wide_count (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o) (kl : IntrinsicSum Q k e l)
    (two : IntrinsicSum Q e e d) (four : IntrinsicSum Q d d f') (hN : rc_count Q e o N) :
    AbcSliceWideCount Q e o k l N := by
  obtain ⟨a,D',m,p,v,V,Nf,ad,lD,kD,vd,vV,hD,hm,nm,hv,Vp⟩ :=
    abc_slice_indices w hk nk kl hN two four
  obtain ⟨K,u,q,F,H,widths,hK,hu,hq,Km,qV,FH⟩ := abc_output_widths w hm nm hv vV
  obtain ⟨L,dm,hL,_⟩ := abc_power w (rc_succ (count_one w) two) (roc_live w (count_one w) two) hm
  obtain ⟨Z,hZ,nZ,room⟩ := abc_output_ceiling w two hu hK hm hq (rc_succ hv vV)
    (roc_live w hv vV) Km qV FH hL
  refine ⟨Z,hZ,nZ,?_⟩
  intro z G A hz Zz rz GN zA
  have nz : ¬ SameRow Q z o := fun zo =>
    read_no_back w Zz ⟨Z,hZ,an_swap w ((rc_add_zero w zo).mpr am_refl)⟩
  obtain ⟨B,C,W,U,R,Y,hB,eB,uB,Bq,zC,BK,hW,nW,Wm,LU,zV,RY⟩ := room z hz Zz
  obtain ⟨t,x,y,wt,tl,zk,xy⟩ := abc_slice_take w two dm (rc_succ hk kl) hk hD lD kD Vp hz nz
    hW nW Wm LU zV RY
  refine ⟨W,t,x,y,hW,wt,tl,zk,xy,?_⟩
  refine abc_slope_list w (R := fun b c j r =>
    ∃ i, AbcWord Q e o B m b j i ∧ AbcWord Q e o B m c i r) hW ?_ ?_
  · exact fun _ _ _ => abc_slice_wide_code w kl two four Nf ad lD kD vd hm nm hv hz rz GN zA
      widths hB eB uB Bq zC BK
  intro b c j b' c' j' r r' _ _ _ first second same
  obtain ⟨jj,bb,cc⟩ := abc_label_pair w hB first second same
  exact ⟨bb,cc,jj⟩

#print axioms AbcSliceWideCount
#print axioms abc_slice_wide_count
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
