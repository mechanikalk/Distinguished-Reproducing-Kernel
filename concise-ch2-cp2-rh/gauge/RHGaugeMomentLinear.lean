import RHGaugeMomentTrace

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
variable {K L : X → X → X → Prop} {sign : Bool}

variable {g h : X} {U V W Z : X × X}
variable {A B : (X × X) → (X × X) → Prop} {R : X → X → Prop}
variable {E F : X × X}

/-- Two names of the same input rows give the same output rows.
    In particular the graph is single valued on the recovered carrier. -/
theorem gauge_moment_rows (w : rw_marked Q e o f M D P)
    (all : hs_defined Q e A) (out : ∀ U V, A U V → Aligned Q e V.1)
    (sk : GaugeSkew Q e o sign A) (ru : Aligned Q e U.1)
    (uv : A U V) (wz : A W Z) (uw : SameRow Q U.1 W.1) (uw' : SameRow Q U.2 W.2) :
    SameRow Q V.1 Z.1 ∧ SameRow Q V.2 Z.2 := by
  have sc : hs_smul Q e o e U W :=
    ⟨am_move w am_one_left am_refl am_refl uw,am_move w am_one_left am_refl am_refl uw'⟩
  have h := gauge_moment_scale w all out sk ru uv wz sc
  exact ⟨am_congr w am_one_left h.1 am_refl am_refl,am_congr w am_one_left h.2 am_refl am_refl⟩

/-- Test the sum of two images against an arbitrary input. Skewness
    transfers the test to the input sum, where the pairing is additive. -/
theorem gauge_moment_add (w : rw_marked Q e o f M D P)
    (all : hs_defined Q e A) (out : ∀ U V, A U V → Aligned Q e V.1)
    (sk : GaugeSkew Q e o sign A) (ru : Aligned Q e U.1) (rw : Aligned Q e W.1)
    (uv : A U V) (wz : A W Z) (ef : A E F)
    (uw : IntrinsicSum Q U.1 W.1 E.1) (uw' : IntrinsicSum Q U.2 W.2 E.2) :
    IntrinsicSum Q V.1 Z.1 F.1 ∧ IntrinsicSum Q V.2 Z.2 F.2 := by
  have add := (an_group w).reversible.toProbeSum.total
  have rv := out _ _ uv
  have rz := out _ _ wz
  obtain ⟨b,vz⟩ := add V.1 Z.1
  obtain ⟨c,vz'⟩ := add V.2 Z.2
  obtain ⟨_,_,bc⟩ := hp_resolve w (an_sum_axis w rv rz vz) c
  obtain ⟨_,_,fc⟩ := hp_resolve w (out _ _ ef) F.2
  have eq := hp_separate w (sign:=sign) bc fc (by
    intro C x i j cx ci cj
    obtain ⟨Y,cy⟩ := all (C.1,x) cx.1.1
    have ry := out _ _ cy
    obtain ⟨a,yu⟩ := hs_total w sign ry ru Y.2 U.2
    obtain ⟨s,yw⟩ := hs_total w sign ry rw Y.2 W.2
    obtain ⟨p,cv⟩ := hs_total w sign cx.1.1 rv x V.2
    obtain ⟨q,cz⟩ := hs_total w sign cx.1.1 rz x Z.2
    obtain ⟨h,as'⟩ := add a s
    obtain ⟨l,pq⟩ := add p q
    have ap := sk _ _ _ _ _ _ cy uv yu cv
    have sq := sk _ _ _ _ _ _ cy wz yw cz
    have hl := raq_medial w ap sq as' pq ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1
    have ye := hs_add_right w (T:=Y) (U:=U) (V:=W) (W:=E) yu yw uw uw' as'
    have cl := hs_add_right w (T:=(C.1,x)) (U:=V) (V:=Z) (W:=(b,c)) cv cz vz vz' pq
    exact am_trans (hs_unique w ci cl) (an_unique w hl (sk _ _ _ _ _ _ cy ef ye cj)))
  exact ⟨(ag_rows w am_refl am_refl eq.1.1).mp vz,(ag_rows w am_refl am_refl eq.2).mp vz'⟩

/-- Exact evaluation on the entire affine line through (1,x) with
    velocity (0,j). The linear coefficient is A(0,j). -/
theorem gauge_moment_jet (w : rw_marked Q e o f M D P)
    (all : hs_defined Q e A) (out : ∀ U V, A U V → Aligned Q e V.1)
    (sk : GaugeSkew Q e o sign A) (av : A (e,x) V) (aw : A (o,j) W)
    (rj : am_mul Q e o r j u) (xu : IntrinsicSum Q x u y) (az : A (e,y) Z) :
    ∃ p q, am_mul Q e o r W.1 p ∧ am_mul Q e o r W.2 q ∧
      IntrinsicSum Q V.1 p Z.1 ∧ IntrinsicSum Q V.2 q Z.2 := by
  obtain ⟨B,ab⟩ := all (o,u) (am_null w)
  have sc : hs_smul Q e o r (o,j) (o,u) := ⟨am_zero_right w (ad_axis w rj),rj⟩
  have wb := gauge_moment_scale w all out sk (am_null w) aw ab sc
  exact ⟨B.1,B.2,wb.1,wb.2,gauge_moment_add w all out sk am_unit (am_null w) av ab az
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).2 xu⟩

def GaugeMomentLinear (Q : X → X → Prop) (e o : X) (A : (X × X) → (X × X) → Prop) :=
  (∀ (U V W Z : X × X), Aligned Q e U.1 → A U V → A W Z → SameRow Q U.1 W.1 → SameRow Q U.2 W.2 →
    SameRow Q V.1 Z.1 ∧ SameRow Q V.2 Z.2) ∧
  (∀ (U V W Z : X × X) r, Aligned Q e U.1 → A U V → A W Z → hs_smul Q e o r U W → hs_smul Q e o r V Z) ∧
  (∀ (U V W Z E F : X × X), Aligned Q e U.1 → Aligned Q e W.1 → A U V → A W Z → A E F →
    IntrinsicSum Q U.1 W.1 E.1 → IntrinsicSum Q U.2 W.2 E.2 →
    IntrinsicSum Q V.1 Z.1 F.1 ∧ IntrinsicSum Q V.2 Z.2 F.2) ∧
  ∀ x j r u y V W Z, A (e,x) V → A (o,j) W → am_mul Q e o r j u → IntrinsicSum Q x u y →
    A (e,y) Z → ∃ p q, am_mul Q e o r W.1 p ∧ am_mul Q e o r W.2 q ∧
      IntrinsicSum Q V.1 p Z.1 ∧ IntrinsicSum Q V.2 q Z.2

theorem gauge_moment_linear (w : rw_marked Q e o f M D P)
    (all : hs_defined Q e A) (out : ∀ U V, A U V → Aligned Q e V.1)
    (sk : GaugeSkew Q e o sign A) : GaugeMomentLinear Q e o A :=
  ⟨fun _ _ _ _ => gauge_moment_rows w all out sk,
    fun _ _ _ _ _ => gauge_moment_scale w all out sk,
    fun _ _ _ _ _ _ => gauge_moment_add w all out sk,
    fun _ _ _ _ _ _ _ _ => gauge_moment_jet w all out sk⟩

#print axioms gauge_moment_rows
#print axioms gauge_moment_add
#print axioms gauge_moment_jet
#print axioms GaugeMomentLinear
#print axioms gauge_moment_linear
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
