import ParticleTurnsArea
import ParticleTurnsReverse

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

variable {F' G' H' I' J' : X → X → Prop}

variable {A' B' C' D' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Saturation of the output and exact preservation of the pairing
    suffice for actions on the two tables, including surjectivity. -/
theorem particle_turns_action (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ph : PowerSpace Q e o K r H')
    (keep : ∀ x y u v a, AreaOutput Q e o f H' x u → AreaOutput Q e o f H' y v →
      ap_value Q e o x y a → ap_value Q e o u v a) :
    TableAction K (AreaOutput Q e o f H') ∧ TableAction L (AreaOutput Q e o f H') := by
  have sol : rax_solution Q e K L := rax_solution_iff.mpr
    (au_criterion.mpr ⟨o,f,M,D₀,P,w,kc,lp⟩)
  have ck : TableAction K (AreaOutput Q e o f H') := by
    apply hs_pair_to_action w kc lp
    · intro x
      obtain ⟨u,xu,_⟩ := particle_area_total w kc two three ph x
      exact ⟨u,xu⟩
    · intro x y z xy yz l
      obtain ⟨u,i,j,k,b,p,xl,xi,lj,uk,yl,ib,pj⟩ := xy l
      exact ⟨u,i,j,k,b,p,xl,xi,lj,uk,wa_compat w yl yz am_refl am_refl,ib,pj⟩
    exact fun {_ _ _ _ _} => keep _ _ _ _ _
  exact ⟨ck,(hs_same_group sol _).2.mp ck⟩

/-- The pinned reversal converts area preservation into preservation
    of the pairing on precisely the same inputs. -/
theorem particle_turns_seed (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o)
    (rev : ReverseReading K L Z') (cells : ∀ x y, Z' x y → K x y e ∧ L x y e)
    (pin : Z' e f)
    (ph : PowerSpace Q e o K r H') (partner : PartnerRead Q e o Z' H' H')
    (square : ∀ x y z, AreaOutput Q e o f H' x y →
      AreaOutput Q e o f H' y z → IntrinsicSum Q x z o) :
    TableAction K (AreaOutput Q e o f H') ∧ TableAction L (AreaOutput Q e o f H') := by
  apply particle_turns_action w kc lp two three ph
  intro x y u v a xu yv xy
  obtain ⟨p,yp⟩ := rev.1 y
  obtain ⟨q,vq⟩ := rev.1 v
  have xp := (particle_turns_pair w kc lp rev cells pin yp).mpr xy
  have pq := particle_turns_reverse w kc lp two three neg rev cells pin ph partner yp vq yv
  exact (particle_turns_pair w kc lp rev cells pin vq).mp
    (particle_turns_area w kc two three neg ph square x p u q a xu pq xp)

#print axioms particle_turns_action
#print axioms particle_turns_seed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
