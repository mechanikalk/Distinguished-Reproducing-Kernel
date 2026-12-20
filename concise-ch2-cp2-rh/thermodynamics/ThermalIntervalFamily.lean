import ThermalFullStep
import ThermalModes
import ThermalUnweighted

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

/-- Fix the two totals before choosing either shell. All admissible
    count pairs and every realization of the measured step are covered. -/
theorem thermal_interval_family (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ca : rc_count Q e o a) (cb : rc_count Q e o b) (nb : ¬ SameRow Q b o)
    (bd : IntrinsicSum Q b b d) (low : ro_less Q e o d a) :
    ∃ Z U N G W, ModeReading Q e o K L a b Z U N ∧
      (∃ r s g, IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧ IntrinsicSum Q e g o ∧
        am_mul Q e o s G g ∧ am_mul Q e o r W g) ∧
      (∀ x, ∃ y q R S V, WeightedStep Q e o K L a b x y q R S V) ∧
      ∀ x y q R S V, ¬ SameRow Q x o → WeightedStep Q e o K L a b x y q R S V →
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
  obtain ⟨r,s,n,j,m,i,k,l,two,three,bb,nn,jn,sa,_,_,pn,_,_,_,_,_,mk,jl,kn,pos,_⟩ :=
    thermal_rates w ca cb nb
  have pk := pos.mpr (ro_lt_rows w low ((an_group w).single bd bb) am_refl)
  obtain ⟨Z,U,N,read,_,_,_,ky,lb,_⟩ :=
    thermal_modes w k' l' ca cb nb two three bb nn jn sa mk jl kn pn pk
  obtain ⟨r',s',_,_,_,_,_,g,G,W,two',three',_,_,_,_,_,_,_,_,_,ew,sg',rg',_⟩ :=
    thermal_raw_pair w k' l'
  have rr := (an_group w).single two' two
  have ss := (an_group w).single ((ag_rows w rr am_refl am_refl).mp three') three
  have sg := am_move w sg' ss am_refl am_refl
  have rg := am_move w rg' rr am_refl am_refl
  exact ⟨Z,U,N,G,W,read,⟨r,s,g,two,three,ew,sg,rg⟩,thermal_step_exists w k' l' ca cb,
    fun _ _ _ _ _ _ nx step =>
      thermal_full_step w k' l' two three bb nn jn sa mk jl kn pn pk ew sg rg ky lb nx step⟩

#print axioms thermal_interval_family
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
