import ThermalCompareBlocks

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

/-- The secants from j and m to a common final count i are
    strictly ordered. Use the slope at m to separate the two blocks. -/
theorem thermal_last_secants (w : rw_marked Q e o f M D P)
    (pt : ro_positive Q e o t) (et : ro_less Q e o e t)
    (pj : ro_positive Q e o j) (pn : ro_positive Q e o n)
    (pk : ro_positive Q e o k) (cn : rc_count Q e o n)
    (ck : rc_count Q e o k) (jn : IntrinsicSum Q j n m)
    (mk : IntrinsicSum Q m k i) (jl : IntrinsicSum Q j l i)
    (kn : IntrinsicSum Q k n l)
    (ja : CountMean Q e o t j a) (mb : CountMean Q e o t m b)
    (ic : CountMean Q e o t i c)
    (ra : Aligned Q e a) (rb : Aligned Q e b)
    (lv : am_mul Q e o l v p) (ap : IntrinsicSum Q a p c)
    (kz : am_mul Q e o k z q) (bq : IntrinsicSum Q b q c) :
    ro_positive Q e o v ∧ ro_less Q e o v z := by
  have nt : ¬ SameRow Q t e := fun te => ro_strict w et (am_rev te)
  have rt := am_star_axis w (ro_self w pt.1)
  have cj : rc_count Q e o j := by
    obtain ⟨_,_,pow,_⟩ := ja
    exact rpow_count pow
  have cm := count_add w cj cn jn
  have pm := ro_rise w pj.1 pn jn
  have pl := ro_rise w pk.1 pn kn
  have pi' := ro_rise w pm.1 pk mk
  have ac := thermal_mean_increase w pt nt pj ja (count_add w ck cn kn) pl.2 jl ic
  have ao : IntrinsicSum Q a o a := (rc_add_zero w am_refl).mpr am_refl
  have op := (thermal_translate w ao ap).mpr ac
  have ov := (ro_dilate w pl (am_zero_right w (ad_axis w lv)) lv).mpr op
  obtain ⟨d,_,jd⟩ := thermal_mean_step w rt cj pj
  obtain ⟨u,_,mu⟩ := thermal_mean_step w rt cm pm
  obtain ⟨h,_,ih⟩ := thermal_mean_step w rt (count_add w cm ck mk) pi'
  obtain ⟨g,r,_,ng,ar⟩ := thermal_mean_chord w pn ra rb
  have gu := ((thermal_mean_span w pt nt pj ja jd cn pn jn mb mu ng ar).1 et).2
  have uz := ((thermal_mean_span w pt nt pm mb mu ck pk mk ic ih kz bq).1 et).1
  have gz := thermal_strict_weak w gu uz
  obtain ⟨y,nz,_⟩ := am_total w (ad_axis w ng) z
  obtain ⟨x,lz,_⟩ := am_total w (ad_axis w lv) z
  have qr := az_difference w bq ap ar
  have qy := ad_right w (an_group w) kn kz nz lz
  have ry := (ro_dilate w pn ng nz).mp gz
  exact ⟨(ro_pos_iff w).mpr ov,(ro_dilate w pl lv lz).mpr ((thermal_translate w qr qy).mp ry)⟩

#print axioms thermal_last_secants
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
