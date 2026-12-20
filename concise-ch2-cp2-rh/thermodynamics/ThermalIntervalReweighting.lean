import RHPolarSelection
import ThermalIntervalFamily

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

/-- The same two interval readings at every measured start and
    every nonidentity step. At counts (3,1) the unit followed by
    itself gives a strict example inside every selected pair. -/
theorem thermal_interval_reweighting (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result := ∃ r s, IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧
      (∀ a b d, rc_count Q e o a → rc_count Q e o b → ¬ SameRow Q b o →
        IntrinsicSum Q b b d → ro_less Q e o d a →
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
                  ro_less Q e o l h ∧ ro_less Q e o h u) ∧
      ∃ Z U N G W y q R S V, ModeReading Q e o K L s e Z U N ∧
        (∃ g, IntrinsicSum Q e g o ∧ am_mul Q e o s G g ∧ am_mul Q e o r W g) ∧
        WeightedStep Q e o K L s e e y q R S V ∧
        ∃ H T E C J p v A F Y B X₁ X₂,
          ShellRow Q e o K L y H T E C J ∧ Amplitude Q e o K e o p ∧
          rpow_at Q e o p s v ∧ ro_positive Q e o v ∧
          am_mul Q e o v E R ∧ am_mul Q e o v C S ∧ am_mul Q e o v J V ∧
          StepLoss Q e o E C G W A F ∧ StepLoss Q e o R S Z U Y B ∧
          am_mul Q e o v A X₁ ∧ am_mul Q e o v F X₂ ∧
          ro_less Q e o X₁ Y ∧ ro_less Q e o Y A ∧ ro_less Q e o X₂ B ∧ ro_less Q e o B F ∧
          ∃ z' i' j' r' s' t' d c g H₀ T₀ E₀ C₀ J₀ H₁ T₁ E₁ C₁ J₁ p₀ p₁ v₀ v₁
            a₀ b₀ a₁ b₁ f₀ g₀ f₁ g₁ m h l u,
            K e e d ∧ K e e c ∧ K z' z' g ∧ am_mul Q e o d c g ∧
            WeightedStep Q e o K L s e z' i' j' r' s' t' ∧
            ShellRow Q e o K L y H₀ T₀ E₀ C₀ J₀ ∧ ShellRow Q e o K L i' H₁ T₁ E₁ C₁ J₁ ∧
            am_mul Q e o H₀ H H₁ ∧ Amplitude Q e o K e o p₀ ∧ Amplitude Q e o K z' o p₁ ∧
            rpow_at Q e o p₀ s v₀ ∧ rpow_at Q e o p₁ s v₁ ∧ am_mul Q e o v₀ v v₁ ∧
            StepLoss Q e o R S Z U a₀ b₀ ∧ StepLoss Q e o r' s' Z U a₁ b₁ ∧
            StepLoss Q e o E₀ C₀ G W f₀ g₀ ∧ StepLoss Q e o E₁ C₁ G W f₁ g₁ ∧
            ShellWeight Q e o K L G W H₀ E₀ J₀ H₁ m ∧
            IntrinsicSum Q f₀ m f₁ ∧ IntrinsicSum Q a₀ h a₁ ∧
            am_mul Q e o v₁ m l ∧ am_mul Q e o v₀ m u ∧
            ro_less Q e o l h ∧ ro_less Q e o h u
    result ∧ hs_member K L result := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,f,_,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  refine ⟨o,_,_,ra_origin w,sol,?_⟩
  intro result
  suffices out : result from ⟨out,(hs_member_rule sol _).mp out⟩
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨r,two⟩ := add e e
  obtain ⟨s,three⟩ := add r e
  have one := count_one w
  refine ⟨r,s,two,three,fun _ _ _ ca cb nb bd low =>
    thermal_interval_family w k' l' ca cb nb bd low,?_⟩
  obtain ⟨Z,U,N,G,W,read,⟨r',s',g,two',three',ew,sg,rg⟩,make,test⟩ :=
    thermal_interval_family w k' l' (rc_succ (rc_succ one two) three)
      one (am_one_live w) two (roc_next w three)
  have rr := (an_group w).single two' two
  have ss := (an_group w).single ((ag_rows w rr am_refl am_refl).mp three') three
  obtain ⟨y,q,R,S,V,step⟩ := make e
  obtain ⟨H,T,E,C,J,p,v,A,F,Y,B,X₁,X₂,row,px,pa,pv,ve,vc,vj,raw,loss,va,vf,ay,ya,fb,bf,trans⟩ :=
    test e y q R S V (am_one_live w) step
  exact ⟨Z,U,N,G,W,y,q,R,S,V,read,
    ⟨g,ew,am_move w sg ss am_refl am_refl,am_move w rg rr am_refl am_refl⟩,
    step,H,T,E,C,J,p,v,A,F,Y,B,X₁,X₂,row,px,pa,pv,ve,vc,vj,raw,loss,va,vf,ay,ya,fb,bf,
    trans e y q R S V step⟩

#print axioms thermal_interval_reweighting
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
