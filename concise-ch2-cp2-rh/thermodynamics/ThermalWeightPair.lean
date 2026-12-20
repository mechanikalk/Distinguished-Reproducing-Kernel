import ThermalWidthExchange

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

/-- Read the transfer of a weighted step from the two unweighted
    increments on its repeated shell. -/
theorem thermal_same_transfer (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (eu : IntrinsicSum Q e u o) (sy : am_mul Q e o s Y u) (rb : am_mul Q e o r B u)
    (step : WeightedStep Q e o K L a b x y q R S V) :
    ∃ H T E C J p v A F g, ShellRow Q e o K L y H T E C J ∧
      Amplitude Q e o K x o p ∧ rpow_at Q e o p a v ∧
      am_mul Q e o v E R ∧ am_mul Q e o v C S ∧ am_mul Q e o v J V ∧
      StepLoss Q e o E C Y B A F ∧ am_mul Q e o s A g ∧ IntrinsicSum Q F g J := by
  obtain ⟨_,_,_,_,_,H,T,E,C,J,p,_,v,_,row,px,_,_,_,_,_,_,_,pa,ve,vc,vj⟩ := step
  obtain ⟨_,A,F,_,loss,_,_,_,_,_,g,_,_,_,_,_,_,_,_,sa,fg,_⟩ :=
    thermal_raw_shell w k' l' two three eu sy rb row
  exact ⟨H,T,E,C,J,p,v,A,F,g,row,px,pa,ve,vc,vj,loss,sa,fg⟩

/-- The same order test gives unique increments on every weighted
    step below the critical ratio. Both are positive off the origin. -/
theorem thermal_weight_pair (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ca : rc_count Q e o a) (cb : rc_count Q e o b) (nb : ¬ SameRow Q b o)
    (bb : IntrinsicSum Q b b p) (low : ro_less Q e o p a) :
    ∃ r s n j m i k l Y B, IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧
      am_mul Q e o s a i ∧ IntrinsicSum Q b b n ∧ IntrinsicSum Q n n j ∧
      IntrinsicSum Q j n m ∧ WidthUnits Q e o e n n ∧
      WidthLoss Q e o e i m k ∧ WidthLoss Q e o e i j l ∧
      IntrinsicSum Q m k i ∧ IntrinsicSum Q j l i ∧ IntrinsicSum Q k n l ∧
      ro_positive Q e o Y ∧ ro_positive Q e o B ∧ am_mul Q e o k Y n ∧ am_mul Q e o l B n ∧
      (∀ y b', (∀ x z q R S V, WeightedStep Q e o K L a b x z q R S V →
        WidthMatch Q e o k l n y b' R S V) ↔ SameRow Q y Y ∧ SameRow Q b' B) ∧
      (∀ x, ∃ y q R S V, WeightedStep Q e o K L a b x y q R S V) ∧
      ∀ x y q R S V, WeightedStep Q e o K L a b x y q R S V →
        ∃ A F, StepLoss Q e o R S Y B A F ∧
          (SameRow Q x o → SameRow Q A o ∧ SameRow Q F o) ∧
          (¬ SameRow Q x o → ro_positive Q e o A ∧ ro_positive Q e o F) ∧
          WidthExchange Q e o k l n S V A F ∧
          ∀ c d, WidthExchange Q e o k l n S V c d → SameRow Q c A ∧ SameRow Q d F := by
  obtain ⟨r,s,n,j,m,i,k,l,two,three,bn,nn,jn,sa,_,wn,pn,wk,wl,_,_,_,mk,jl,kn,pos,_⟩ :=
    thermal_rates w ca cb nb
  have pk := pos.mpr (ro_lt_rows w low ((an_group w).single bb bn) am_refl)
  have pl := ro_rise w pk.1 pn kn
  obtain ⟨Y,py,ky,uy⟩ := thermal_divide w pk pn
  obtain ⟨B,pb,lb,ub⟩ := thermal_divide w pl pn
  obtain ⟨_,_,_,_,_,_,_,_,tests⟩ := thermal_all_tests w k' l' ca cb nb k l n
  refine ⟨r,s,n,j,m,i,k,l,Y,B,two,three,sa,bn,nn,jn,wn,wk,wl,mk,jl,kn,py,pb,ky,lb,?_,
    thermal_step_exists w k' l' ca cb,?_⟩
  · intro y b'
    exact (tests y b').2.trans ⟨fun pair => ⟨(uy y).mp pair.1,(ub b').mp pair.2⟩,
      fun eq => ⟨(uy y).mpr eq.1,(ub b').mpr eq.2⟩⟩
  intro x y q R S V step
  obtain ⟨sv,_,_,_,_,_,_,_,_,_,_,_,rc,sb⟩ := thermal_channels w k' l' two three bn nn jn sa step
  obtain ⟨A,F,loss,_⟩ := thermal_step_loss w (ad_axis w rc) (ad_axis w sb) Y B
  obtain ⟨zero,live⟩ := thermal_weight_sign w k' l' two three bn nn jn sa mk jl kn pn pk ky lb nb step loss
  exact ⟨A,F,loss,zero,live,thermal_exchange_test w pn sv kn ky lb loss⟩

#print axioms thermal_same_transfer
#print axioms thermal_weight_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
