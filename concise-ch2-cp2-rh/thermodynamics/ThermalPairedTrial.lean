import ThermalSquareStep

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

/-- Apply a trial twice. Both subtractions use the same two upper
    readings. The lower channel is never tested. -/
theorem thermal_paired_trial (w : rw_marked Q e o f M D P)
    (test : UpperTest Q e o K L a b G W Y B)
    (nx : ¬ SameRow Q x o) (step : WeightedStep Q e o K L a b x y q R S V)
    (row : ShellRow Q e o K L y H T E C J) (ve : am_mul Q e o v E R)
    (nx' : ¬ SameRow Q X₁ o) (next : WeightedStep Q e o K L a b X₁ X₂ u r s t)
    (outer : ShellRow Q e o K L X₂ h l m n j) (zm : am_mul Q e o z m r)
    (sv : IntrinsicSum Q S V R) (rr : am_mul Q e o R R r) (ss : am_mul Q e o S S s)
    (rd : IntrinsicSum Q R d e) (sg : IntrinsicSum Q S g e)
    (vd : am_mul Q e o V d i) (vg : am_mul Q e o V g k)
    (raw : StepLoss Q e o E C G W U N) (raw' : StepLoss Q e o m n G W A F)
    (pu : ro_positive Q e o U) (pa : ro_positive Q e o A)
    (pv : ro_less Q e o p v) (pz : ro_less Q e o p z)
    (pu' : am_mul Q e o p U Z₁) (pa' : am_mul Q e o p A Z₂) :
    ∃ D' E' M' N' J' K' H', am_mul Q e o R D' M' ∧ am_mul Q e o S D' N' ∧
      am_mul Q e o i Y J' ∧ am_mul Q e o k B K' ∧
      IntrinsicSum Q M' K' H' ∧ IntrinsicSum Q N' J' H' ∧ IntrinsicSum Q D' H' E' ∧
      ro_less Q e o Z₁ D' ∧ RadialLe Q e o D' U ∧
      ro_less Q e o Z₂ E' ∧ RadialLe Q e o E' A := by
  obtain ⟨D',f',loss,_⟩ := thermal_step_loss w (ad_axis w rr) (ad_axis w ss) Y B
  obtain ⟨E',g',M',N',J',K',H',endLoss,rm,sn,ij,kk,mk,nj,dh⟩ :=
    thermal_square_losses w sv rr ss rd sg vd vg loss
  obtain ⟨w₁,vw,_⟩ := am_total w (ad_axis w ve) U
  obtain ⟨w₂,zw,_⟩ := am_total w (ad_axis w zm) A
  obtain ⟨wd,du⟩ := test _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ nx step row ve raw loss vw
  obtain ⟨we,ea⟩ := test _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ nx' next outer zm raw' endLoss zw
  have ru := am_star_axis w (ro_self w pu.1)
  have ar := am_star_axis w (ro_self w pa.1)
  have z₁ := (ro_dilate w pu (aq_comm w pu' ru) (aq_comm w vw ru)).mp pv
  have z₂ := (ro_dilate w pa (aq_comm w pa' ar) (aq_comm w zw ar)).mp pz
  exact ⟨D',E',M',N',J',K',H',rm,sn,ij,kk,mk,nj,dh,
    thermal_strict_weak w z₁ wd,du,thermal_strict_weak w z₂ we,ea⟩

#print axioms thermal_paired_trial
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
