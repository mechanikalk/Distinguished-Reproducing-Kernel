import RHJoinedSquare

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}
variable {A B C E F G H I J N R T U V W Y Z : X}

/-- A fixed offset on two terms cancels. Scaling by h multiplies
    the remainder by h. -/
theorem joined_scale (w : rw_marked Q e o f M D P)
    (tx : IntrinsicSum Q t x a) (ty : IntrinsicSum Q t y b)
    (tz : IntrinsicSum Q t z c) (tv : IntrinsicSum Q t v g)
    (ax : am_mul Q e o h A x) (by' : am_mul Q e o h B y)
    (cz : am_mul Q e o h C z) (gv : am_mul Q e o h G v)
    (ab : IntrinsicSum Q A B U) (gc : IntrinsicSum Q G C V)
    (vq : IntrinsicSum Q V q U) (hq : am_mul Q e o h q r) :
    ∃ i j, IntrinsicSum Q a b i ∧ IntrinsicSum Q g c j ∧ IntrinsicSum Q j r i := by
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨_,tt⟩ := add t t
  obtain ⟨i,ai⟩ := add a b
  obtain ⟨j,gj⟩ := add g c
  obtain ⟨_,hu,_⟩ := am_total w (ad_axis w hq) U
  obtain ⟨_,hv,_⟩ := am_total w (ad_axis w hq) V
  have tu := raq_medial w tx ty tt (ag_distrib w ab ax by' hu) ai
  have tv' := raq_medial w tv tz tt (ag_distrib w gc gv cz hv) gj
  exact ⟨i,j,ai,gj,defect_assoc w tv' (ag_distrib w vq hv hq hu) tu⟩

/-- For any two scalars the difference of the diagonal and crossed
    sums is 6 N(x²−y²). This remainder is always self-adjoint. -/
theorem joined_distance (w : rw_marked Q e o f M D P) (kval : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lval : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e t) (three : IntrinsicSum Q t e n) (six : IntrinsicSum Q n n h)
    (xx : am_mul Q e o x x u) (yy : am_mul Q e o y y v)
    (vd : IntrinsicSum Q v d u) (dn : NormAt Q e o d q)
    (xa : EvenCell Q e o K L x x a) (yb : EvenCell Q e o K L y y b)
    (xc : EvenCell Q e o K L x y c) (yg : EvenCell Q e o K L y x g) :
    ∃ i j r, IntrinsicSum Q a b i ∧ IntrinsicSum Q g c j ∧
    am_mul Q e o h q r ∧ IntrinsicSum Q j r i ∧ ro_real_square Q e o r ∧
    am_star Q e o r r ∧ (SameRow Q j i ↔ SameRow Q d o) := by
  have group := an_group w
  have add := group.reversible.toProbeSum.total
  obtain ⟨A,ua,_⟩ := ap_total w u u
  obtain ⟨B,vb,_⟩ := ap_total w v v
  obtain ⟨C,uc,_⟩ := ap_total w u v
  obtain ⟨G,vg,_⟩ := ap_total w v u
  obtain ⟨_,ab⟩ := add A B
  obtain ⟨_,gc⟩ := add G C
  have vq := joined_length w ua vb uc vg vd (norm_pair_axis w dn) ab gc
  obtain ⟨_,ax,tx⟩ := joined_square w kval lval two three six xx xx xa ua
  obtain ⟨_,by',ty⟩ := joined_square w kval lval two three six yy yy yb vb
  obtain ⟨_,cz,tz⟩ := joined_square w kval lval two three six xx yy xc uc
  obtain ⟨_,gv,tv⟩ := joined_square w kval lval two three six yy xx yg vg
  obtain ⟨r,hq,_⟩ := am_total w (ad_axis w ax) q
  obtain ⟨i,j,ai,gj,jr⟩ := joined_scale w tx ty tz tv ax by' cz gv ab gc vq hq
  have pt := ro_rise w (ro_unit w).1 (ro_unit w) two
  have pn := ro_rise w pt.1 (ro_unit w) three
  have ph := ro_rise w pn.1 pn six
  have pr := ro_product w ph.1 (ro_diag w (norm_pair_axis w dn)) hq
  refine ⟨i,j,r,ai,gj,hq,jr,pr,ro_self w pr,?_,?_⟩
  · intro eq
    have ro := group.cancel jr (group.reversible.toProbeSum.zero (ra_origin w) j).2 (am_rev eq)
    exact (norm_zero w dn).mp (((am_zero w hq).mp ro).resolve_left ph.2)
  intro zero
  have ro := (am_zero w hq).mpr (.inr ((norm_zero w dn).mpr zero))
  exact (rc_add_zero w ro).mp jr

#print axioms joined_scale
#print axioms joined_distance
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
