import ThermalIntervalChannels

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

/-- Recover the reciprocal coordinates on the measured step
    itself. The outer multiplier is the measured amplitude raised
    to the original count. -/
theorem thermal_shell_increments (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (bb : IntrinsicSum Q b b n) (nn : IntrinsicSum Q n n j) (jn : IntrinsicSum Q j n m)
    (sa : am_mul Q e o s a i) (mk : IntrinsicSum Q m k i) (jl : IntrinsicSum Q j l i)
    (kn : IntrinsicSum Q k n l) (pn : ro_positive Q e o n) (pk : ro_positive Q e o k)
    (ew : IntrinsicSum Q e g o) (sg : am_mul Q e o s G g) (rg : am_mul Q e o r W g)
    (ky : am_mul Q e o k Z n) (lb : am_mul Q e o l U n)
    (nx : ¬ SameRow Q x o) (step : WeightedStep Q e o K L a b x y q R S V) :
    ∃ H T E C J p v A F Y B X₁ X₂,
      ShellRow Q e o K L y H T E C J ∧ Amplitude Q e o K x o p ∧
      rpow_at Q e o p a v ∧ ro_positive Q e o v ∧
      am_mul Q e o v E R ∧ am_mul Q e o v C S ∧ am_mul Q e o v J V ∧
      StepLoss Q e o E C G W A F ∧ StepLoss Q e o R S Z U Y B ∧
      am_mul Q e o v A X₁ ∧ am_mul Q e o v F X₂ ∧
      ro_less Q e o X₁ Y ∧ ro_less Q e o Y A ∧ ro_less Q e o X₂ B ∧ ro_less Q e o B F := by
  obtain ⟨h,z,d,c,g',H,T,E,C,J,p,u',v,rx,ry,px,_,_,hb,_,_,_,_,pa,ve,vc,vj⟩ := step
  obtain ⟨u,pu,_,uu,uz⟩ := thermal_root w k' l' rx px
  obtain ⟨hz,_⟩ := thermal_coefficients w k' l' rx
  obtain ⟨_,hh,hc,_⟩ := thermal_coefficients w k' l' ry
  obtain ⟨i₁,xx,_⟩ := ap_total w x x
  have ex := (shell_equations (m:=o) w xx).1.mp rx.1
  have high : ro_less Q e o e h := ⟨i₁,⟨ro_diag w xx,fun zo => nx ((ah_anisotropic w xx).mp zo)⟩,ex⟩
  have ez := (ro_dilate w (compact_positive w rx.1) hz (am_one_right w (ad_axis w hz))).mpr high
  have ue := (thermal_square_lt w pu uu).mpr ez
  obtain ⟨t,rt,nt,_,ut,tu,_⟩ := am_inverse w (ad_axis w uu) pu.2
  have pt : ro_positive Q e o t := ⟨ro_quot w pu.1 (ro_unit w).1 pu.2 tu,nt⟩
  have et := (ro_dilate w pu (am_one_right w (ad_axis w uu)) ut).mpr ue
  obtain ⟨y',tt,_⟩ := am_total w rt t
  have yz := aq_quad w tu tu tt uu am_one_left
  have th := am_move w tt am_refl am_refl
    ((am_cancel w (ro_times w pu pu uu).2 (am_reverse w yz) (am_reverse w hz)).mpr am_refl)
  have rn := (ri_double w two).mpr bb
  have tn := thermal_iterate w (rpow_succ (rpow_one w rt) two th) hb rn
  have tj := rpow_add w tn tn nn hh
  have tm := rpow_add w tn tj (an_swap w jn) hc
  have ui := thermal_iterate w (rpow_succ (rpow_succ (rpow_one w (ad_axis w uu)) two uu)
    three uz) pa sa
  obtain ⟨b',_,uj,_⟩ := rpow_total w (ad_axis w uu) (rpow_count tj)
  obtain ⟨G',_,um,_⟩ := rpow_total w (ad_axis w uu) (rpow_count tm)
  obtain ⟨I,_,ti,_⟩ := rpow_total w rt (rpow_count ui)
  have eg := (rpow_product w tu tm um).mp (rpow_unit w (rpow_count tm))
  have cc := (rpow_product w tu tj uj).mp (rpow_unit w (rpow_count tj))
  have iv := (rpow_product w tu ti ui).mp (rpow_unit w (rpow_count ti))
  have pl := ro_rise w pk.1 pn kn
  have uk := thermal_cancel_power w pu ui um (am_compose w ve eg (am_one_right w (ad_axis w ve))) mk pk
  have ul := thermal_cancel_power w pu ui uj (am_compose w vc cc (am_one_right w (ad_axis w vc))) jl pl
  obtain ⟨A,F,raw,_⟩ := thermal_step_loss w (rpow_axis w tm) (rpow_axis w tj) G W
  obtain ⟨Y,B,loss,_⟩ := thermal_step_loss w (rpow_axis w uk) (rpow_axis w ul) Z U
  obtain ⟨X₁,qa,_⟩ := am_total w (ad_axis w ve) A
  obtain ⟨X₂,qf,_⟩ := am_total w (ad_axis w ve) F
  have pv := rpow_positive w pu ui
  exact ⟨H,T,E,C,J,p,v,A,F,Y,B,X₁,X₂,ry,px,pa,pv,ve,vc,vj,raw,loss,qa,qf,
    thermal_interval_channels w two three nn pt pu et ue ut (ro_rise w pn.1 pn nn)
      pn pk (rpow_count tn) jn mk jl kn tj tm ti uk ul pv vc ve (am_reverse w iv)
      ew sg rg raw ky lb loss qa qf⟩

#print axioms thermal_shell_increments
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
