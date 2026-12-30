import ThermalExcessCount
import ThermalFourGrid
import ThermalWindowJoint
import ThermalCoupledComplement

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

/-- Every grid reaching the two contact quadrances yields a
    count equation for the weighted energy. Its only trial solution
    is the same at all resolutions and for all count names. -/
theorem thermal_excess_grid (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s) (five : IntrinsicSum Q r s k)
    (six : am_mul Q e o s r g) (half : am_mul Q e o r B e)
    (cm : rc_count Q e o m) (nm : ¬ SameRow Q m o) (mp : am_mul Q e o m p e)
    (pair : CoupledModes Q e o K L r s m p T S F G a b A N U V)
    (bx : IntrinsicSum Q B x E) (rx : am_mul Q e o r x y)
    (scale : ∃ t, am_mul Q e o H Z t ∧ am_mul Q e o s t y)
    (mh : IntrinsicSum Q m e h) (hh : IntrinsicSum Q h h n)
    (tm : am_mul Q e o n T m) (se : am_mul Q e o n S e)
    (first : ModeReading Q e o K L n m X₁ B₁ Z₁) (last : ModeReading Q e o K L n e X₂ B₂ Z₂)
    (prod : am_mul Q e o Z₁ Z₂ Z) :
    ∃ q t a' b' y' u i', IntrinsicSum Q T T q ∧ IntrinsicSum Q S S t ∧
      IntrinsicSum Q a' i' q ∧ IntrinsicSum Q b' u t ∧ am_mul Q e o u m i' ∧
      IntrinsicSum Q y' u e ∧ ro_positive Q e o u ∧
      SpanReach Q e o y' b' ∧ SpanReach Q e o y' t ∧
      ∀ v w', IntrinsicSum Q v w' e → ro_positive Q e o w' →
        SpanReach Q e o v b' → SpanReach Q e o v t →
        ∃ C₁ C₂ G₁ G₂ D J, IntrinsicSum Q q C₁ e ∧ IntrinsicSum Q a' C₂ e ∧
          IntrinsicSum Q t G₁ e ∧ IntrinsicSum Q b' G₂ e ∧
          WindowBox Q e o v w' C₁ C₂ G₁ G₂ D ∧ WindowBox Q e o v w' i' i' u u J ∧
          rc_count Q e o D ∧ ro_positive Q e o D ∧ rc_count Q e o J ∧ ro_positive Q e o J ∧
          am_mul Q e o D Z J ∧
          ∀ D' J', WindowBox Q e o v w' C₁ C₂ G₁ G₂ D' → WindowBox Q e o v w' i' i' u u J' →
            ∀ W, (∃ f' h' a'' b'', am_mul Q e o r W f' ∧ am_mul Q e o D' f' h' ∧
              am_mul Q e o H J' a'' ∧ am_mul Q e o s a'' b'' ∧ IntrinsicSum Q D' b'' h') ↔ SameRow Q W E := by
  obtain ⟨⟨q,t,tt,ss,qt⟩,_⟩ := thermal_coupled_complement w two mp pair
  obtain ⟨h',_,_,_,a',b',_,_,_,_,_,_,_,_,em,ht,rq,sa,rt,sb⟩ :=
    thermal_four_cells w two tt ss qt pair
  obtain ⟨_,u,i',_,_,sh,pu,gu,ur,us,bu,mr,ms,ui,uj,um,aw⟩ :=
    thermal_four_ranks w two three cm em qt ht rq sa rt sb
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  have ps := ro_rise w pr.1 (ro_unit w) three
  obtain ⟨_,_,sk,_⟩ := thermal_divide w ps (ro_rise w pr.1 ps five)
  obtain ⟨_,_,y',_,_,_,_,_,_,yu,_,_,endpt,_⟩ :=
    thermal_four_grid w kc lp two three five cm em sh pu gu sk
  obtain ⟨_,_,top,base,all⟩ := thermal_four_test w two three cm qt pu yu ur us bu
    mr ms ui uj um aw endpt
  have rr := ad_axis w half
  have rs := ad_axis w six
  have sq := aq_comm w (am_compose w um ms uj) rs
  have ra := aq_comm w (am_compose w um mr ui) rr
  have pm : ro_positive Q e o m := ⟨roc_nonnegative w cm,nm⟩
  refine ⟨q,t,a',b',y',u,i',tt,ss,aw,bu,um,yu,pu,base,top,?_⟩
  intro v w' vw pw rb' rt'
  obtain ⟨reach,rq',ra'⟩ := (all _ _ vw pw).2 ⟨rb',rt'⟩
  obtain ⟨C₁,C₂,G₁,G₂,D,_,J,qc,ac,tg,bg,_,_,_,_,_,_,den,_,gap,cd,pd,_,cj,_,dj,_⟩ :=
    thermal_window_joint w kc lp two three five six cm nm mh hh tm se pair first last prod
      tt ss (ro_times w pu pm um) pu sq ra aw (aq_comm w us rs) (aq_comm w ur rr) bu
      vw pw reach rq' ra' rt' rb'
  refine ⟨C₁,C₂,G₁,G₂,D,J,qc,ac,tg,bg,den,gap,cd,pd,cj,gap.2.1,dj,?_⟩
  intro D' J' den' gap'
  obtain ⟨_,hz,sy⟩ := scale
  exact thermal_excess_count w two half bx rx hz sy den'.2.1
    (am_move w dj (thermal_range_unique w den den') am_refl (thermal_range_unique w gap gap'))

#print axioms thermal_excess_grid
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
