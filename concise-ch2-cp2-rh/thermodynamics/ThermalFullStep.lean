import ThermalMeasuredInterval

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

/-- One choice of loss readings serves every starting shell. -/
theorem thermal_full_step (w : rw_marked Q e o f M D P)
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
      ro_less Q e o X₁ Y ∧ ro_less Q e o Y A ∧ ro_less Q e o X₂ B ∧ ro_less Q e o B F ∧
      ∀ z i j r s t, WeightedStep Q e o K L a b z i j r s t →
        ∃ z' i' j' r' s' t' d c g H₀ T₀ E₀ C₀ J₀ H₁ T₁ E₁ C₁ J₁ p₀ p₁ v₀ v₁
          a₀ b₀ a₁ b₁ f₀ g₀ f₁ g₁ m h l u,
          K z z d ∧ K x x c ∧ K z' z' g ∧ am_mul Q e o d c g ∧
          WeightedStep Q e o K L a b z' i' j' r' s' t' ∧
          ShellRow Q e o K L i H₀ T₀ E₀ C₀ J₀ ∧ ShellRow Q e o K L i' H₁ T₁ E₁ C₁ J₁ ∧
          am_mul Q e o H₀ H H₁ ∧ Amplitude Q e o K z o p₀ ∧ Amplitude Q e o K z' o p₁ ∧
          rpow_at Q e o p₀ a v₀ ∧ rpow_at Q e o p₁ a v₁ ∧ am_mul Q e o v₀ v v₁ ∧
          StepLoss Q e o r s Z U a₀ b₀ ∧ StepLoss Q e o r' s' Z U a₁ b₁ ∧
          StepLoss Q e o E₀ C₀ G W f₀ g₀ ∧ StepLoss Q e o E₁ C₁ G W f₁ g₁ ∧
          ShellWeight Q e o K L G W H₀ E₀ J₀ H₁ m ∧
          IntrinsicSum Q f₀ m f₁ ∧ IntrinsicSum Q a₀ h a₁ ∧
          am_mul Q e o v₁ m l ∧ am_mul Q e o v₀ m u ∧
          ro_less Q e o l h ∧ ro_less Q e o h u := by
  obtain ⟨H,T,E,C,J,p,v,A,F,Y,B,X₁,X₂,row,px,pa,pv,ve,vc,vj,raw,loss,va,vf,ay,ya,fb,bf⟩ :=
    thermal_shell_increments w k' l' two three bb nn jn sa mk jl kn pn pk ew sg rg ky lb nx step
  exact ⟨H,T,E,C,J,p,v,A,F,Y,B,X₁,X₂,row,px,pa,pv,ve,vc,vj,raw,loss,va,vf,ay,ya,fb,bf,
    fun _ _ _ _ _ _ start =>
      thermal_measured_interval w k' l' step row px pa pv ve vc raw loss va vf ay ya fb bf start⟩

#print axioms thermal_full_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
