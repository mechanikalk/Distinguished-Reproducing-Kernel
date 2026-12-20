import AbcSlicePack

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

variable {B C D' G H K T V W Z : X}

/-- The tag uses three intervals of the same length W. The
    code within an interval recovers both inputs and the multiplier. -/
theorem abc_slice_encode (w : rw_marked Q e o f M D P)
    (kl : IntrinsicSum Q k e l) (ll : IntrinsicSum Q l l i) (ih : IntrinsicSum Q i e h)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e T)
    (hD : rc_count Q e o D') (hDm : am_mul Q e o h D' m)
    (sD : am_mul Q e o s D' p) (pi' : IntrinsicSum Q p i v)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (hz : rc_count Q e o z) (rz : AbcRadical Q e o z G)
    (widths : AbcOutputWidths Q e o m v K u q)
    (hB : rc_count Q e o B) (eB : Smaller Q e o e B) (uB : Smaller Q e o u B)
    (Bq : rpow_at Q e o B q C) (zC : Within Q e o z C) (BK : rpow_at Q e o B K W)
    (WT : am_mul Q e o W T V) (hit : AbcSliceEntry Q e o k l z G s a b j) :
    ∃ r, rc_count Q e o r ∧ Smaller Q e o r V ∧ AbcSliceCode Q e o z G d B m W a b j r := by
  obtain ⟨t,x,y,I,R,g,S,U,Z,pair,ht,tT,gI,gR,IR,jg,hS,nS,Sm,zv,UZ⟩ :=
    abc_slice_pack w kl ll ih two three hD hDm sD pi' hm nm hz rz hit
  obtain ⟨b',_,_,_,hb,bm,bv,mm,ii,un,nK⟩ := widths
  obtain ⟨H,Bu,_⟩ := abc_power w hB (abc_digits_base_live w eB) (count_mul w hb (rpow_count zv) bv)
  have SH := abc_output_places w hm nm hB eB hb bm bv hz Bq zC Bu hS nS Sm zv UZ
  obtain ⟨A,hA,AW,words⟩ :=
    abc_output_layout w hB eB hm gI gR hit.1.1 hit.1.2.1 IR jg Bu SH uB mm ii un nK BK
  obtain ⟨r,L,hr,rV,Wt,LA⟩ := abc_slice_tag w (abc_power_count w hB BK) hA AW ht tT WT
  exact ⟨r,hr,rV,t,x,y,A,L,pair,ht,hA,AW,Wt,LA,words⟩

#print axioms abc_slice_encode
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
