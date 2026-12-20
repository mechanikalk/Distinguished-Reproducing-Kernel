import AbcSliceWide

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

variable {B C D' G K N W A' a' f' : X}

/-- If z ≤ G^N, two original columns suffice even when j exceeds G². -/
theorem abc_slice_wide_code (w : rw_marked Q e o f M D P)
    (kl : IntrinsicSum Q k e l) (two : IntrinsicSum Q e e d)
    (four : IntrinsicSum Q d d f') (Nf : am_mul Q e o N f' a')
    (ad : IntrinsicSum Q a' d D') (lD : am_mul Q e o l D' m)
    (kD : am_mul Q e o k D' p) (vd : IntrinsicSum Q v d p)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) (hv : rc_count Q e o v)
    (hz : rc_count Q e o z) (rz : AbcRadical Q e o z G) (GN : rpow_at Q e o G N A')
    (zA : Within Q e o z A') (widths : AbcOutputWidths Q e o m v K u q)
    (hB : rc_count Q e o B) (eB : Smaller Q e o e B) (uB : Smaller Q e o u B)
    (Bq : rpow_at Q e o B q C) (zC : Within Q e o z C) (BK : rpow_at Q e o B K W)
    (hit : AbcOutputSlice Q e o k l z a b j) :
    ∃ i, rc_count Q e o i ∧ Smaller Q e o i W ∧
      ∃ r, AbcWord Q e o B m a j r ∧ AbcWord Q e o B m b r i := by
  obtain ⟨i,t,g,S,U,Z,gi,gt,it,jg,hS,nS,Sm,zv,UZ⟩ :=
    abc_slice_wide w kl two four Nf ad lD kD vd hm nm hv rz GN zA hit
  obtain ⟨b',_,_,_,hb,bm,bv,mm,ii,un,nK⟩ := widths
  obtain ⟨H,Bu,_⟩ := abc_power w hB (abc_digits_base_live w eB) (count_mul w hb hv bv)
  have SH := abc_output_places w hm nm hB eB hb bm bv hz Bq zC Bu hS nS Sm zv UZ
  exact abc_output_layout w hB eB hm gi gt hit.1 hit.2.1 it jg Bu SH uB mm ii un nK BK

#print axioms abc_slice_wide_code
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
