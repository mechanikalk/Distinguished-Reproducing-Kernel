import ThermalChordLoss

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

/-- Compare the weighted increments with the raw increments
    times the outer amplitude. Each correction is q n i times
    a secant or a difference of secants. -/
theorem thermal_outer_increments (w : rw_marked Q e o f M D P)
    (pt : ro_positive Q e o t) (et : ro_less Q e o e t)
    (pj : ro_positive Q e o j) (pn : ro_positive Q e o n)
    (pk : ro_positive Q e o k) (cn : rc_count Q e o n) (ck : rc_count Q e o k)
    (jn : IntrinsicSum Q j n m) (mk : IntrinsicSum Q m k i)
    (jl : IntrinsicSum Q j l i) (kn : IntrinsicSum Q k n l)
    (tj : rpow_at Q e o t j C) (tm : rpow_at Q e o t m E) (ti : rpow_at Q e o t i H)
    (pq : ro_positive Q e o q) (qc : am_mul Q e o q C S)
    (qe : am_mul Q e o q E R) (qh : am_mul Q e o q H e)
    (ja : CountMean Q e o t j a) (mb : CountMean Q e o t m b)
    (ra : Aligned Q e a) (rb : Aligned Q e b)
    (na : am_mul Q e o n a F) (nb : am_mul Q e o n b I)
    (kx : am_mul Q e o k x p) (rp : IntrinsicSum Q R p e) (nx : am_mul Q e o n x U)
    (ly : am_mul Q e o l y h) (sh : IntrinsicSum Q S h e) (ny : am_mul Q e o n y B)
    (af : IntrinsicSum Q A F I) (yb : IntrinsicSum Q Y B U)
    (qa : am_mul Q e o q A X₁) (qf : am_mul Q e o q F X₂) :
    ro_less Q e o X₁ Y ∧ ro_less Q e o X₂ B := by
  have pm := ro_rise w pj.1 pn jn
  have pl := ro_rise w pk.1 pn kn
  have pi' := ro_rise w pm.1 pk mk
  obtain ⟨c,rc,ic⟩ := thermal_count_mean w tj.1 (rpow_count ti) pi'
  obtain ⟨v,g,_,lv,ag⟩ := thermal_mean_chord w pl ra rc
  obtain ⟨z,r,_,kz,br⟩ := thermal_mean_chord w pk rb rc
  obtain ⟨pv,vz⟩ := thermal_last_secants w pt et pj pn pk cn ck jn mk jl kn ja mb ic ra rb lv ag kz br
  obtain ⟨d,qi,_⟩ := am_total w (ad_axis w qe) i
  obtain ⟨s,nd,_⟩ := am_total w (ad_axis w na) d
  have ps := ro_times w pn (ro_times w pq pi' qi) nd
  have rs := am_star_axis w (ro_self w ps.1)
  obtain ⟨G,sv,_⟩ := am_total w rs v
  obtain ⟨J,sz,_⟩ := am_total w rs z
  obtain ⟨W,qI,_⟩ := am_total w (ad_axis w qe) I
  have fg := thermal_chord_restore w tj ti qc qh jl pl ja ic lv ag ly sh na ny qf qi nd sv
  have big := thermal_chord_restore w tm ti qe qh mk pk mb ic kz br kx rp nb nx qI qi nd sz
  have gj := (ro_dilate w ps sv sz).mp vz
  have raw := ag_distrib w (an_swap w af) qf qa qI
  obtain ⟨Z,aj⟩ := (an_group w).reversible.toProbeSum.total X₁ J
  obtain ⟨T,aG⟩ := (an_group w).reversible.toProbeSum.total X₁ G
  have yg := az_difference w (an_swap w yb) (az_rotate w raw aj big) fg
  exact ⟨(thermal_translate w (an_swap w aG) (an_swap w yg)).mpr
    ((thermal_translate w aG aj).mp gj),G,ro_times w ps pv sv,fg⟩

#print axioms thermal_outer_increments
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
