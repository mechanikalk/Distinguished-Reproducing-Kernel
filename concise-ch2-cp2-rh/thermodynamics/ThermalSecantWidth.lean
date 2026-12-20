import ThermalDensityFacts
import ThermalIteration
import ThermalModeRadius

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

/-- Quadrance is strictly increasing with the form diagonal. -/
theorem thermal_secant_rise (w : rw_marked Q e o f M D P)
    (row : ShellRow Q e o K L x h t d c j) (last : ShellRow Q e o K L z H T E C J)
    (read : hs_read Q e o true e x e o q t) (endpt : hs_read Q e o true e z e o p T)
    (lt : ro_less Q e o h H) : ro_less Q e o q p := by
  obtain ⟨a,xx,_⟩ := ap_total w x x
  obtain ⟨b,zz,_⟩ := ap_total w z z
  have first : RadialCell Q e o h q a := ⟨x,t,row.1,xx,read⟩
  have final : RadialCell Q e o H p b := ⟨z,T,last.1,zz,endpt⟩
  exact (thermal_cell_order w first final).1.mp ((thermal_translate w
    ((shell_equations (m:=o) w xx).1.mp row.1)
    ((shell_equations (m:=o) w zz).1.mp last.1)).mpr lt)

/-- The same quadrance difference v, multiplied by the two endpoint
    diagonals, gives both coordinates of the quotient shell. -/
theorem thermal_secant_width (w : rw_marked Q e o f M D P)
    (row : ShellRow Q e o K L x h t d c j) (last : ShellRow Q e o K L z H T E C J)
    (step : ShellRow Q e o K L y k s A B i)
    (read : hs_read Q e o true e x e o q t) (endpt : hs_read Q e o true e z e o p T)
    (probe : hs_read Q e o true e y e o r s)
    (hk : am_mul Q e o h k H) (qv : IntrinsicSum Q q v p)
    (lt : ro_less Q e o h H) :
    ro_less Q e o e k ∧ ro_positive Q e o v ∧ am_mul Q e o h v r ∧
      ∀ a, am_mul Q e o k r a → am_mul Q e o H v a := by
  have ht := am_reverse w (radial_inverse w row.1 read)
  have ks := am_reverse w (radial_inverse w step.1 probe)
  obtain ⟨b,ts,_⟩ := am_total w (ad_axis w (am_reverse w ht)) s
  have tt := (am_cancel w (compact_positive w last.1).2 (aq_quad w ht ks hk ts am_one_left)
    (am_reverse w (radial_inverse w last.1 endpt))).mpr am_refl
  obtain ⟨a,qa,tr,_⟩ := thermal_width w read probe endpt (am_move w ts am_refl am_refl tt)
  have tv := am_move w tr am_refl am_refl ((an_group w).cancel qa qv am_refl)
  obtain ⟨u,hu,_⟩ := am_total w (ad_axis w hk) v
  have hv := am_move w hu am_refl am_refl (am_rev (am_assoc w ht tv am_one_left hu))
  have qp := thermal_secant_rise w row last read endpt lt
  have pv := (ro_pos_iff w).mpr ((thermal_translate w
    ((rc_add_zero w am_refl).mpr am_refl) qv).mpr qp)
  exact ⟨(ro_dilate w (compact_positive w row.1) (am_one_right w (ad_axis w hk)) hk).mpr lt,
    pv,hv,fun _ kr => am_compose w (aq_comm w hk (ad_axis w ks)) hv kr⟩

#print axioms thermal_secant_rise
#print axioms thermal_secant_width
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
