import ThermalMassCounts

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

/-- Clear both copies of the reciprocal denominator. The equation
    L G=9 F gives m ((mL) N) = 9 (mF)^2, with mL=3(mF)+4m. -/
theorem thermal_mass_clear (w : rw_marked Q e o f M D P)
    (cm : rc_count Q e o m) (cs : rc_count Q e o s) (cc : rc_count Q e o c)
    (mf : am_mul Q e o m F x) (xx : am_mul Q e o x x y)
    (sf : am_mul Q e o s F z) (zc : IntrinsicSum Q z c l)
    (lg : am_mul Q e o l G i) (df : am_mul Q e o d F i)
    (fg : am_mul Q e o F G N) (cx : rc_count Q e o x) (cn : rc_count Q e o N) :
    ∃ b v, rc_count Q e o b ∧ am_mul Q e o m b v ∧ am_mul Q e o d y v := by
  have rm := ad_axis w mf
  have rd := ad_axis w df
  have rx := ad_axis w xx
  obtain ⟨a,ml,_⟩ := am_total w rm l
  obtain ⟨h,mc,_⟩ := am_total w rm c
  obtain ⟨j,mz,_⟩ := am_total w rm z
  have sx := raq_cross w mf sf mz
  have ca := count_add w (count_mul w cs cx sx) (count_mul w cm cc mc)
    (ag_distrib w zc mz mc ml)
  have ra := am_star_axis w (rc_self w ca)
  obtain ⟨b,an,_⟩ := am_total w ra N
  obtain ⟨v,mb,_⟩ := am_total w rm b
  obtain ⟨k,ma,_⟩ := am_total w rm a
  obtain ⟨u,kn,_⟩ := am_total w (am_closed w ma ra) N
  have kn' := am_move w kn am_refl am_refl (am_assoc w ma an kn mb)
  obtain ⟨t,mi,_⟩ := am_total w rm i
  have dx := raq_cross w mf df mi
  obtain ⟨j',ag,_⟩ := am_total w ra G
  have ag' := am_move w ag am_refl am_refl (am_assoc w ml lg ag mi)
  have xt := aq_quad w ma fg mf ag' kn'
  obtain ⟨p,dy,_⟩ := am_total w rd y
  have rt := am_closed w dx rx
  have tx := aq_comm w xt rt
  exact ⟨b,v,count_mul w ca cn an,mb,am_move w dy am_refl am_refl
    (am_rev (am_assoc w dx xx tx dy))⟩

/-- If the normalized product N is a recovered count then the
    peak count m divides nine. Both coefficients of the difference
    are constructed from recovered counts. -/
theorem thermal_mass_divides (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (four : am_mul Q e o r r c) (nine : am_mul Q e o s s d)
    (cm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (em : IntrinsicSum Q e m h) (hh : am_mul Q e o h h x)
    (mf : am_mul Q e o m F x) (sf : am_mul Q e o s F z)
    (zc : IntrinsicSum Q z c l) (lg : am_mul Q e o l G i) (df : am_mul Q e o d F i)
    (fg : am_mul Q e o F G N) (cn : rc_count Q e o N) :
    ∃ v, rc_count Q e o v ∧ ¬ SameRow Q v o ∧ am_mul Q e o m v d := by
  have ce := count_one w
  have cr := rc_succ ce two
  have cs := rc_succ cr three
  have cd := count_mul w cs cs nine
  have ch := count_add w ce cm em
  have cx := count_mul w ch ch hh
  obtain ⟨y,xx,_⟩ := am_total w (am_star_axis w (rc_self w cx)) x
  obtain ⟨b,v,cb,mb,dy⟩ := thermal_mass_clear w cm cs (count_mul w cr cr four)
    mf xx sf zc lg df fg cx cn
  have rm := ad_axis w mf
  obtain ⟨u,_,cu,mu,ea⟩ := thermal_count_square_step w cm ce (am_one_right w rm) em hh
  obtain ⟨j,g,cj,mj,eg⟩ := thermal_count_square_step w cm cu mu ea xx
  have rd := ad_axis w dy
  obtain ⟨a,dj,_⟩ := am_total w rd j
  obtain ⟨t,dg,_⟩ := am_total w rd g
  have ma := raq_cross w dj mj dg
  have xd := an_swap w (ag_distrib w eg (am_one_right w rd) dg dy)
  have ps := ro_rise w (ro_rise w (ro_unit w).1 (ro_unit w) two).1 (ro_unit w) three
  exact thermal_count_multiple w ⟨roc_nonnegative w cm,nm⟩ (ro_times w ps ps nine)
    (count_mul w cd cj dj) cb ma mb xd

#print axioms thermal_mass_clear
#print axioms thermal_mass_divides
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
