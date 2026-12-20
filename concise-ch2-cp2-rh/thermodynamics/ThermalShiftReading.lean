import ThermalShiftFit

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

/-- A shift h of a rate k multiplies the ratio of the old and
    new readings by 1+vx, where kx=i and h=vi. -/
theorem thermal_shift_factor (w : rw_marked Q e o f M D P)
    (nv : ro_real_square Q e o v) (px : ro_positive Q e o x)
    (nk : ¬ SameRow Q k o) (kx : am_mul Q e o k x i)
    (vi : am_mul Q e o v i h) (kh : IntrinsicSum Q k h t)
    (ky : am_mul Q e o k Y n) (ty : am_mul Q e o t y n) :
    ∃ p g, am_mul Q e o v x p ∧ IntrinsicSum Q e p g ∧
      am_mul Q e o k g t ∧ am_mul Q e o g y Y := by
  obtain ⟨p,vx,_⟩ := am_total w (ad_axis w vi) x
  obtain ⟨g,ep⟩ := (an_group w).reversible.toProbeSum.total e p
  have kp := raq_cross w vx kx vi
  obtain ⟨u,ku,_⟩ := am_total w (ad_axis w kx) g
  have kg := am_move w ku am_refl am_refl ((an_group w).single
    (ag_distrib w ep (am_one_right w (ad_axis w kx)) kp ku) kh)
  have rg := am_star_axis w (ro_self w (ro_add w (ro_unit w).1
    (ro_product w nv px.1 vx) ep))
  obtain ⟨l,gy,_⟩ := am_total w rg y
  obtain ⟨c,kl,_⟩ := am_total w (ad_axis w kx) l
  have yl := (am_cancel w nk ky kl).mpr (am_assoc w kg gy ty kl)
  exact ⟨p,g,vx,ep,kg,am_move w gy am_refl am_refl (am_rev yl)⟩

/-- Keep b fixed. Simultaneously increase both measured rates,
    and recover the new readings in the same geometry. -/
theorem thermal_shift_reading (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ca : rc_count Q e o a) (cb : rc_count Q e o b) (nb : ¬ SameRow Q b o)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (bb : IntrinsicSum Q b b n) (nn : IntrinsicSum Q n n j) (jn : IntrinsicSum Q j n m)
    (sa : am_mul Q e o s a i) (mk : IntrinsicSum Q m k i) (jl : IntrinsicSum Q j l i)
    (kn : IntrinsicSum Q k n l) (pn : ro_positive Q e o n) (pk : ro_positive Q e o k)
    (ky : am_mul Q e o k Y n) (lb : am_mul Q e o l B n) (yb : am_mul Q e o Y B Z)
    (kx : am_mul Q e o k x i) (lw : am_mul Q e o l W i)
    (px : ro_positive Q e o x) (pw : ro_positive Q e o W)
    (xw : IntrinsicSum Q x W E) (prod : am_mul Q e o x W N)
    (pa : ro_positive Q e o a) (cc : rc_count Q e o c) (ac : IntrinsicSum Q a c d) (av : am_mul Q e o a v c) :
    ∃ y b' z R, ModeReading Q e o K L d b y b' z ∧ ro_positive Q e o z ∧
      (∀ U V t, ModeReading Q e o K L d b U V t → SameRow Q t z) ∧
      am_mul Q e o R z Z ∧ ShiftFit Q e o v E N R ∧
      (∃ p g, am_mul Q e o v x p ∧ IntrinsicSum Q e p g ∧ am_mul Q e o g y Y) ∧
      (∃ q h, am_mul Q e o v W q ∧ IntrinsicSum Q e q h ∧ am_mul Q e o h b' B) := by
  have cs := rc_succ (rc_succ (count_one w) two) three
  obtain ⟨h,sc,_⟩ := am_total w (ad_axis w sa) c
  have nh := roc_nonnegative w (count_mul w cs cc sc)
  have iv := am_compose w sa av sc
  obtain ⟨v',va⟩ := ap_divide w (ad_axis w av) (am_star_axis w (rc_self w cc)) pa.2
  have vv := (am_cancel w pa.2 (aq_comm w va (ad_axis w av)) av).mpr am_refl
  have nv := ro_transport w (ro_quot w pa.1 (roc_nonnegative w cc) pa.2 va) vv
  have vi := aq_comm w iv (am_star_axis w (ro_self w nv))
  obtain ⟨i',si,_⟩ := am_total w (ad_axis w sa) d
  have ih := ag_distrib w ac sa sc si
  obtain ⟨p,kh⟩ := (an_group w).reversible.toProbeSum.total k h
  obtain ⟨q,lh⟩ := (an_group w).reversible.toProbeSum.total l h
  have pq := an_swap w (az_rotate w (an_swap w kn) kh lh)
  have pp := ro_rise w nh pk (an_swap w kh)
  obtain ⟨y,b',z,read,_,_,pz,py,qb,yb',only⟩ := thermal_modes w k' l' (count_add w ca cc ac) cb nb
    two three bb nn jn si (az_rotate w mk kh ih) (az_rotate w jl lh ih) pq pn pp
  obtain ⟨t,G,vx,et,_,gy⟩ := thermal_shift_factor w nv px pk.2 kx vi kh ky py
  obtain ⟨u,H,vw,eu,_,hb⟩ := thermal_shift_factor w nv pw (ro_rise w pk.1 pn kn).2 lw vi lh lb qb
  obtain ⟨R,gh,_⟩ := am_total w (ad_axis w gy) H
  exact ⟨y,b',z,R,read,pz,fun _ _ _ rd => ((only _ _ _).mp rd).2.2,
    aq_quad w gy hb gh yb' yb,thermal_fit_product w xw prod vx et vw eu gh,
    ⟨t,G,vx,et,gy⟩,⟨u,H,vw,eu,hb⟩⟩

#print axioms thermal_shift_factor
#print axioms thermal_shift_reading
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
