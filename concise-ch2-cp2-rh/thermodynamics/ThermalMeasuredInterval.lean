import ThermalIntervalJoin
import ThermalMixedStep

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

/-- Both differences are taken at the same two measured endpoints.
    The first is the additive shell weight. The second lies strictly
    between its two endpoint reweightings. -/
theorem thermal_measured_interval (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (step : WeightedStep Q e o K L a b x y q R S V)
    (row : ShellRow Q e o K L y H T E C J) (px : Amplitude Q e o K x o p)
    (pa : rpow_at Q e o p a v) (pv : ro_positive Q e o v)
    (ve : am_mul Q e o v E R) (vc : am_mul Q e o v C S)
    (raw : StepLoss Q e o E C G W A F) (loss : StepLoss Q e o R S Z U Y B)
    (va : am_mul Q e o v A X₁) (vf : am_mul Q e o v F X₂)
    (ay : ro_less Q e o X₁ Y) (ya : ro_less Q e o Y A)
    (fb : ro_less Q e o X₂ B) (bf : ro_less Q e o B F)
    (start : WeightedStep Q e o K L a b z i j r s t) :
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
  obtain ⟨first,z',i',j',r',s',t',d,c,g,kd,kc,kg,dc,last,rr,ss,_,applyLoss⟩ :=
    thermal_mixed_loss w k' l' start step
  obtain ⟨a₀,b₀,initial,_⟩ := first Z U
  obtain ⟨a₁,b₁,m,n,_,h,ry,tb,_,mn,ah,_,finalLoss⟩ := applyLoss Z U a₀ b₀ Y B initial loss
  obtain ⟨_,_,_,_,_,H₀,T₀,E₀,C₀,J₀,p₀,_,v₀,_,inner,pz,_,_,_,_,_,_,_,pa₀,ve₀,vc₀,vj₀⟩ := start
  have last' := last
  obtain ⟨_,_,_,_,_,H₁,T₁,E₁,C₁,J₁,p₁,_,v₁,_,outer,pz',_,_,_,_,_,_,_,pa₁,ve₁,vc₁,_⟩ := last'
  have pp := thermal_amp_mul w k' kd kc kg dc pz px pz'
  have vv := (rpow_product w pp pa₀ pa).mp pa₁
  have pv₀ := rpow_positive w ((thermal_amplitude w k' kd).2 _ pz).1 pa₀
  have hh := thermal_interval_join w k' l' inner row outer (ro_times w pv₀ pv vv)
    ve₀ vc₀ ve vc ve₁ vc₁ rr ss
  obtain ⟨pd,nj⟩ := thermal_transport_signs w k' l' inner
  obtain ⟨α,β,M',l,u,da,jf,ij,vl,vu,lh,hu⟩ :=
    thermal_transport_limits w pd nj pv₀ vv ve₀ vj₀ va vf ay ya fb bf ry tb mn
  have weight : ShellWeight Q e o K L G W H₀ E₀ J₀ H₁ M' :=
    ⟨y,H,T,E,C,J,A,F,α,β,row,hh,raw,da,jf,ij⟩
  obtain ⟨_,sq₀,cu₀,_⟩ := thermal_coefficients w k' l' inner
  obtain ⟨_,sq₁,cu₁,_⟩ := thermal_coefficients w k' l' outer
  have rc₀ := am_closed w sq₀ (ad_axis w sq₀)
  have rc₁ := am_closed w sq₁ (ad_axis w sq₁)
  obtain ⟨f₀,g₀,raw₀,_⟩ := thermal_step_loss w (am_closed w cu₀ rc₀) rc₀ G W
  obtain ⟨f₁,g₁,raw₁,_⟩ := thermal_step_loss w (am_closed w cu₁ rc₁) rc₁ G W
  have fm := thermal_weight_end w k' l' inner outer raw₀ raw₁ weight
  exact ⟨z',i',j',r',s',t',d,c,g,H₀,T₀,E₀,C₀,J₀,H₁,T₁,E₁,C₁,J₁,p₀,p₁,v₀,v₁,
    a₀,b₀,a₁,b₁,f₀,g₀,f₁,g₁,M',h,l,u,kd,kc,kg,dc,last,inner,outer,hh,pz,pz',pa₀,pa₁,vv,
    initial,finalLoss,raw₀,raw₁,weight,fm,ah,vl,vu,lh,hu⟩

#print axioms thermal_measured_interval
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
