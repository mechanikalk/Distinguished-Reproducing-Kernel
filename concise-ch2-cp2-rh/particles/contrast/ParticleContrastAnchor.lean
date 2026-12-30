import ParticleContrastSelection

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

variable {F' G' H' I' J' : X → X → Prop}

variable {A' B' C' D' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- After the two orders agree, one observed value away from the
    origin suffices to identify the entire operator graph. -/
theorem particle_order_one (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k) (op : SharedOperator Q e o K L 𝓣)
    (other : SharedOperator Q e o K L 𝓤)
    (first : OrderAgreement Q e o K 𝓣) (second : OrderAgreement Q e o K 𝓤)
    (xx : ap_value Q e o x x j) (nj : ¬ SameRow Q j o)
    (left : OperatorRead Q e o K 𝓣 x z) (right : OperatorRead Q e o K 𝓤 x v)
    (zv : SameRow Q z v) :
    ∀ F' G', 𝓣 F' G' ↔ 𝓤 F' G' := by
  obtain ⟨A,_,fa⟩ := (particle_order_affine w kc lp two three four op).mp first
  obtain ⟨B,_,fb⟩ := (particle_order_affine w kc lp two three four other).mp second
  obtain ⟨q,s,_,_,_,_,row⟩ := particle_row_at w kc lp two three xx
  have rx := row.2.1
  have rq := (particle_order_coordinates w rx).1
  have group := an_group w
  have add := group.reversible.toProbeSum.total
  have zero := group.reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨_,ej⟩ := add e j
  obtain ⟨_,_,_,kq⟩ := (zonal_coordinate (sign:=true) w xx am_refl ej).mp rx
  have nq := fun (h : SameRow Q q o) => nj ((am_zero w kq).mpr (.inr h))
  obtain ⟨g,neg,_⟩ := group.inverse e
  obtain ⟨a,gz⟩ := add g z
  have ea := az_rotate w neg gz (zero z).1
  have aq := fa x q s a rx ⟨z,left,ea⟩
  have bq := fb x q s a rx ⟨v,right,(ag_rows w am_refl am_refl zv).mp ea⟩
  have ab := (am_cancel w nq (aq_comm w aq rq) (aq_comm w bq rq)).mpr am_refl
  apply (particle_operator_tomography w kc lp two three four op other).mpr
  intro i order
  have ci := ((particle_order_range w kc two three four).mp order).1
  obtain ⟨y,p,T,yy,ry⟩ := particle_contrast_shell w kc lp ci
  obtain ⟨b,by'⟩ := (particle_order_change w kc lp two three four op y).1
  obtain ⟨c,cy⟩ := (particle_order_change w kc lp two three four other y).1
  have bc := am_congr w (fa y p T b ry by') (fb y p T c ry cy) ab am_refl
  obtain ⟨u,hit,eb⟩ := by'
  obtain ⟨l,⟨G',m,d,out,gy,kd,dl⟩,ec⟩ := cy
  have ul := group.single ((ag_rows w am_refl bc am_refl).mp eb) ec
  exact ⟨y,u,yy,hit,G',m,d,out,gy,kd,am_move w dl am_refl (am_rev ul) am_refl⟩

/-- At any nonzero shell, matching the measured contrast at a single
    column is equivalent to vanishing of the whole projection trace. -/
theorem particle_order_point (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k) (op : SharedOperator Q e o K L 𝓣)
    (third : am_mul Q e o t h e) (rh : Aligned Q e H) (rw : Aligned Q e W)
    (hh : IntrinsicSum Q H H e) (hw : IntrinsicSum Q H W o)
    (agree : OrderAgreement Q e o K 𝓣)
    (xx : ap_value Q e o x x j) (nj : ¬ SameRow Q j o)
    (rx : hs_read Q e o true e x e o q s) (hit : OperatorRead Q e o K 𝓣 x z) :
    ProjectionTrace Q e o K r t 𝓣 o ↔
      ∃ v, am_mul Q e o H q v ∧ IntrinsicSum Q z v s := by
  have choose := particle_contrast_selection w kc lp two three four op third rh rw hh hw
  constructor
  · intro balance
    exact (particle_contrast_diagonal w kc lp two three rh rw hh hw op
      (choose.mp ⟨agree,balance⟩) rx z).mp hit
  intro test
  have other := particle_weighted_operator w kc lp two three am_unit rh (am_null w) rw
  have selected := (particle_contrast_selection w kc lp two three four other third rh rw hh hw).mpr
    (fun _ _ => Iff.rfl)
  have read := particle_contrast_diagonal w kc lp two three rh rw hh hw other
    (fun _ _ => Iff.rfl) rx
  have same := particle_order_one w kc lp two three four op other agree selected.1 xx nj hit
    ((read z).mpr test) am_refl
  exact (choose.mpr same).2

/-- Either an observed zero on the second shell or the product of
    the two critical spreads is sufficient. These are equivalences
    for the entire class passing the order comparison. -/
theorem particle_order_anchor (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k) (op : SharedOperator Q e o K L 𝓣)
    (third : am_mul Q e o t h e) (rh : Aligned Q e H) (rw : Aligned Q e W)
    (hh : IntrinsicSum Q H H e) (hw : IntrinsicSum Q H W o)
    (agree : OrderAgreement Q e o K 𝓣) (xx : ap_value Q e o x x j)
    (rx : hs_read Q e o true e x e o q s) (hit : OperatorRead Q e o K 𝓣 x z) :
    (SameRow Q j r → (ProjectionTrace Q e o K r t 𝓣 o ↔ SameRow Q z o)) ∧
    (Critical Q e o s → (ProjectionTrace Q e o K r t 𝓣 o ↔ am_mul Q e o s s z)) := by
  have point := fun nj => particle_order_point w kc lp two three four op third rh rw hh hw agree xx nj rx hit
  obtain ⟨v,hq,_⟩ := am_total w rh q
  obtain ⟨g,vg,_⟩ := (an_group w).inverse v
  obtain ⟨b,gs⟩ := (an_group w).reversible.toProbeSum.total g s
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have bv := an_swap w (az_rotate w vg gs (zero s).1)
  have abalance : ¬ SameRow Q j o → (ProjectionTrace Q e o K r t 𝓣 o ↔ SameRow Q z b) := by
    intro nj
    constructor
    · intro balance
      obtain ⟨a,ha,za⟩ := (point nj).mp balance
      have av := am_congr w ha hq am_refl am_refl
      exact (an_group w).cancel (an_swap w ((ag_rows w am_refl av am_refl).mp za))
        (an_swap w bv) am_refl
    intro zb
    exact (point nj).mpr ⟨v,hq,(ag_rows w zb am_refl am_refl).mpr bv⟩
  constructor
  · intro jr
    have bo := (particle_contrast_values w two hh xx rx hq bv).1.mpr jr
    have nj := fun jo => ri_two_live w two (am_trans (am_rev jr) jo)
    exact (abalance nj).trans ⟨fun zb => am_trans zb bo,fun zo => am_trans zo (am_rev bo)⟩
  intro crit
  have je := (particle_contrast_critical w xx rx).1.mp crit
  have sh := ri_half_unique w ((particle_contrast_critical w xx rx).2.mp crit) hh am_refl
  have sb := am_move w ((particle_contrast_square w two hh xx rx hq bv).mp crit)
    (am_rev sh) (am_rev sh) am_refl
  have nj := fun jo => am_one_live w (am_trans (am_rev je) jo)
  exact (abalance nj).trans ⟨fun zb => am_move w sb am_refl am_refl (am_rev zb),
    fun sz => am_congr w sz sb am_refl am_refl⟩

#print axioms particle_order_one
#print axioms particle_order_point
#print axioms particle_order_anchor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
