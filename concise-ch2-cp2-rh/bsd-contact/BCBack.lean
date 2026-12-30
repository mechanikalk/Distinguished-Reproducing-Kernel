import BCGap
import BPObstruction

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}


variable {g h A B C G H R S T U V W Y Z : X}

/-- Recover contact above x from the incidence above z. Comparing
    remainders works even when x and z have the same row. -/
theorem bc_back (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (curve : BSDCubic Q e o K L i p n c)
    (rx : ZRational Q e o x) (rz : ZRational Q e o z)
    (rm : ZRational Q e o m) (ru : ZRational Q e o u)
    (xr : IntrinsicSum Q x n r) (zt : IntrinsicSum Q z n t) (nt : ¬ SameRow Q t o)
    (xx : IntrinsicSum Q x x h) (hz : IntrinsicSum Q h z U)
    (mm : am_mul Q e o m m U) (uu : am_mul Q e o u u t)
    (prod : am_mul Q e o r u d) (cut : BPCut Q e o n c m d z) :
    BPFromContact Q e o c z := by
  have grp := an_group w
  have one := zr_whole w (.inl (count_one w))
  have rn := zr_add w one one two
  have rq := zr_axis w (zr_add w one rn en)
  have rr := zr_add w rx rn xr
  have rd := zr_mul w rr ru prod
  have aU := am_closed w mm (ad_axis w mm)
  obtain ⟨v,md,_⟩ := am_total w (ad_axis w mm) d
  have av := am_closed w md (zr_axis w rd)
  obtain ⟨j,aj,vv,_⟩ := ah_sum w av av
  obtain ⟨a,ea⟩ := grp.reversible.onto e x
  obtain ⟨b,eb⟩ := grp.reversible.onto e z
  have qa := defect_assoc w (an_swap w en) ea (an_swap w xr)
  have qb := defect_assoc w (an_swap w en) eb (an_swap w zt)
  obtain ⟨A,_,left⟩ := bp_column w rq aU aj (zr_axis w (zr_sub w rx one ea)) qa
  obtain ⟨B,_,right⟩ := bp_column w rq aU aj (zr_axis w (zr_sub w rz one eb)) qb
  obtain ⟨H,aa⟩ := grp.reversible.toProbeSum.total a a
  obtain ⟨_,Ht⟩ := grp.reversible.toProbeSum.total H t
  obtain ⟨_,xx',hz'⟩ := bp_total w two ea ea zt aa Ht
  have HT := (ag_rows w am_refl am_refl (grp.single
    ((ag_rows w (grp.single xx' xx) am_refl am_refl).mp hz') hz)).mp Ht
  obtain ⟨R,sq,_⟩ := am_total w (zr_axis w rr) r
  obtain ⟨_,tR,_⟩ := am_total w (am_closed w uu (ad_axis w uu)) R
  have dd := rr_square_product w uu sq (aq_comm w prod (ad_axis w uu)) tR
  have tB := (bp_cut w kc lc hi hp pn two en curve mm md vv dd eb right).mp cut
  have rB := am_move w sq am_refl am_refl ((am_cancel w nt tR tB).mpr am_refl)
  have rt := (bc_gap w left right aa HT).mpr rB
  obtain ⟨_,rA',_⟩ := am_total w (ad_axis w sq) A
  have rA := am_move w rA' am_refl am_refl
    (am_rev (am_assoc w sq rt (aq_comm w tR (am_closed w sq (ad_axis w sq))) rA'))
  obtain ⟨y,line,pt⟩ := (bp_cut w kc lc hi hp pn two en curve mm md vv dd ea left).mpr rA
  exact ⟨x,y,m,h,U,rx,bp_rational_line w rn rm rd rx line,pt,
    (bp_repeat w two en mm md vv ea line left aa HT).mpr rt,xx,hz,mm⟩

#print axioms bc_back
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
