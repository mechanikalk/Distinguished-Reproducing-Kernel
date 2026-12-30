import ThermalSquareLosses

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- Strict increase in both factors of a positive product. -/
theorem thermal_positive_product_lt (w : rw_marked Q e o f M D P)
    (pa : ro_positive Q e o a) (pb : ro_positive Q e o b)
    (ax : ro_less Q e o a x) (by' : ro_less Q e o b y)
    (ab : am_mul Q e o a b c) (xy : am_mul Q e o x y z) : ro_less Q e o c z := by
  have px := (ro_pos_iff w).mpr (ro_trans w ((ro_pos_iff w).mp pa) ax)
  have rb := am_star_axis w (ro_self w pb.1)
  obtain ⟨v,xb,_⟩ := am_total w (ad_axis w xy) b
  exact ro_trans w ((ro_dilate w pb (aq_comm w ab rb) (aq_comm w xb rb)).mp ax)
    ((ro_dilate w px xb xy).mp by')

/-- In the raw polynomial the linear factor increases and the
    radial difference more than doubles under squaring. -/
theorem thermal_raw_four (w : rw_marked Q e o f M D P)
    (ph : ro_positive Q e o h) (eh : ro_less Q e o e h) (hh : am_mul Q e o h h H)
    (et : IntrinsicSum Q e t h) (he : IntrinsicSum Q h e b) (hb : IntrinsicSum Q h b z)
    (bt : am_mul Q e o b t p) (tt : am_mul Q e o t t i) (zi : am_mul Q e o z i W)
    (HE : IntrinsicSum Q H e B) (HB : IntrinsicSum Q H B Z)
    (pp : am_mul Q e o p p j) (Zj : am_mul Q e o Z j Y)
    (ww : IntrinsicSum Q W W x) (xx : IntrinsicSum Q x x y) : ro_less Q e o y Y := by
  have add := (an_group w).reversible.toProbeSum.total
  have pt := (ro_pos_iff w).mpr ((thermal_translate w
    ((rc_add_zero w am_refl).mpr am_refl) et).mpr eh)
  have pb := ro_rise w ph.1 (ro_unit w) he
  have pz := ro_rise w ph.1 pb hb
  have hH := (ro_dilate w ph (am_one_right w (ad_axis w hh)) hh).mp eh
  have bB := (thermal_translate w (an_swap w he) (an_swap w HE)).mp hH
  have zZ := thermal_add_lt w hH bB hb HB
  obtain ⟨a,ee⟩ := add e e
  obtain ⟨c,tc⟩ := add t t
  have ab := (thermal_translate w (an_swap w ee) (an_swap w he)).mp eh
  obtain ⟨v,av,_⟩ := am_total w (am_star_axis w (ro_self w (ro_rise w (ro_unit w).1
    (ro_unit w) ee).1)) t
  have ac := am_move w av am_refl am_refl
    ((an_group w).single (ad_right w (an_group w) ee am_one_left am_one_left av) tc)
  have rt := ad_axis w tt
  have cp := (ro_dilate w pt (aq_comm w ac rt) (aq_comm w bt rt)).mp ab
  obtain ⟨k,tk,_⟩ := am_total w rt c
  obtain ⟨l,cl,_⟩ := am_total w (am_star_axis w (ro_self w (ro_rise w pt.1 pt tc).1)) c
  have ii := ag_distrib w tc tt tt tk
  have kk := ad_right w (an_group w) tc tk tk cl
  have pc := ro_rise w pt.1 pt tc
  have lj := thermal_positive_product_lt w pc pc cp cp cl pp
  obtain ⟨m,zm,_⟩ := am_total w (ad_axis w zi) k
  obtain ⟨n,zn,_⟩ := am_total w (ad_axis w zi) l
  have zx := am_move w zm am_refl am_refl ((an_group w).single (ag_distrib w ii zi zi zm) ww)
  have zy := am_move w zn am_refl am_refl ((an_group w).single (ag_distrib w kk zx zx zn) xx)
  exact thermal_positive_product_lt w pz (ro_times w pc pc cl) zZ lj zy Zj

#print axioms thermal_positive_product_lt
#print axioms thermal_raw_four
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
