import ThermalEmittedCut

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

/-- The difference of the two selected totals is the least upper
    value of finite readings on diagonal outputs, for every report
    satisfying the two tests. Supply a concrete report as well. -/
theorem thermal_total_family (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ca : rc_count Q e o a) (cb : rc_count Q e o b) (nb : ¬ SameRow Q b o)
    (bd : IntrinsicSum Q b b d) (low : ro_less Q e o d a) :
    ∃ Y B Z G W, ModeReading Q e o K L a b Y B Z ∧
      (∃ r s g, IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧ IntrinsicSum Q e g o ∧
        am_mul Q e o s G g ∧ am_mul Q e o r W g) ∧
      IntrinsicSum Q Z B Y ∧ ro_positive Q e o Z ∧
      ChannelCoverage Q e o K L a b (TotalReport Q e o Y B) ∧
      ChannelComposition Q e o K L a b (TotalReport Q e o Y B) ∧
      ChannelWindow Q e o K L a b G W (TotalReport Q e o Y B) ∧
      ((∀ A, EmittedLoss Q e o K L a b (TotalReport Q e o Y B) A → ro_less Q e o A Z) ∧
      (∀ h, ro_positive Q e o h → ∃ A d, EmittedLoss Q e o K L a b (TotalReport Q e o Y B) A ∧
        IntrinsicSum Q A d Z ∧ ro_positive Q e o d ∧ ro_less Q e o d h) ∧
      ∀ c, (∀ A, EmittedLoss Q e o K L a b (TotalReport Q e o Y B) A → RadialLe Q e o A c) ↔ RadialLe Q e o Z c) ∧
      ∀ T : X → X → X → X → Prop, ChannelCoverage Q e o K L a b T →
        ChannelComposition Q e o K L a b T → ChannelWindow Q e o K L a b G W T →
        (∀ A, EmittedLoss Q e o K L a b T A → ro_less Q e o A Z) ∧
        (∀ h, ro_positive Q e o h → ∃ A d, EmittedLoss Q e o K L a b T A ∧
          IntrinsicSum Q A d Z ∧ ro_positive Q e o d ∧ ro_less Q e o d h) ∧
        ∀ c, (∀ A, EmittedLoss Q e o K L a b T A → RadialLe Q e o A c) ↔ RadialLe Q e o Z c := by
  obtain ⟨Y,B,Z,G,W,read,raw,py,pb,_,_,_,cover,law,win,unique,_⟩ :=
    thermal_report_family w k' l' ca cb nb bd low
  obtain ⟨r,s,n,j,m,i,k,l,two,three,bb,nn,jn,sa,_,_,pn,_,_,_,_,_,mk,jl,kn,pos,_⟩ :=
    thermal_rates w ca cb nb
  have pk := pos.mpr (ro_lt_rows w low ((an_group w).single bd bb) am_refl)
  obtain ⟨_,_,_,_,_,_,pz,_,_,_,only⟩ :=
    thermal_modes w k' l' ca cb nb two three bb nn jn sa mk jl kn pn pk
  have pZ := ro_pos_transfer w pz (am_rev ((only Y B Z).mp read).2.2)
  have zb := ((thermal_modes_iff w k' l' ca cb nb two three bb nn jn sa mk jl).mp read).2.2
  exact ⟨Y,B,Z,G,W,read,raw,zb,pZ,cover,law,win,
    thermal_emitted_cut w k' l' ca cb nb bd low py pb pZ zb cover ((unique _ cover).mp ⟨law,win⟩),
    fun T cov comp test => thermal_emitted_cut w k' l' ca cb nb bd low py pb pZ zb cov
      ((unique T cov).mp ⟨comp,test⟩)⟩

#print axioms thermal_total_family
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
