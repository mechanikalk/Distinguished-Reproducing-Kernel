import ParticleTripodLive
import ParticleTripodTest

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

/-- Every nonblank solution of the motion, exchange and perpendicularity
    comparisons has a unique multiplier giving unit mean. -/
theorem particle_tripod_normalize (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (ck : TableAction K R') (dk : TableAction K S') (cl : TableAction L R')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (xy : R' x y) (xz : S' x z)
    (unique : ∀ H' J' a b c, PowerSpace Q e o K r H' → PowerSpace Q e o K r J' →
      H' x a → H' y b → H' z c → J' x a → J' y b → J' z c → Equivalent H' J')
    (pd : PowerSpace Q e o K r D') (dx : D' x e) (dy : D' y e) (dz : D' z e)
    (all : ∀ H' I', PowerSpace Q e o K r H' → PowerSpace Q e o K r I' →
      ∃ a, ColumnPair Q e o K r H' I' a)
    (positive : ∀ H', PowerSpace Q e o K r H' →
      ∃ a, ColumnPair Q e o K r H' H' a ∧ ro_real_square Q e o a ∧
        (SameRow Q a o ↔ ∀ x, H' x o))
    (cycle : CycleReading Q e o K r R' D' (CyclicMean Q e o t x y z)) (T' : X → X → Prop) :
    ∀ H', PowerSpace Q e o K r H' → (∃ u v, H' u v ∧ ¬ SameRow Q v o) →
      SectionMove T' H' H' → (∃ V', SplitMotion Q K H' V') →
      (∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' H' ∧ ColumnPair Q e o K r H' I' o) →
      ∃ c, Aligned Q e c ∧ ¬ SameRow Q c o ∧
        CyclicAxis Q e o r t K x y z R' T' (SectionScale Q e o c H') ∧
        ∀ b, Aligned Q e b → CyclicAxis Q e o r t K x y z R' T' (SectionScale Q e o b H') → SameRow Q b c := by
  rintro H' ph live fixed ⟨V',vk,held,comp⟩ ⟨I',pi,ih,hi⟩
  obtain ⟨a,ra,row⟩ := cycle.2.1 H' ph
  have na : ¬ SameRow Q a o := fun ao =>
    particle_tripod_nonzero w kc lp two three neg ck dk cl back xy xz unique pd dx dy dz
      all positive ph live pi ih hi ((row o).mpr (am_rev ao))
  obtain ⟨c,rc,nc,_,_,ca,_⟩ := am_inverse w ra na
  have scale := (particle_power_space w kc lp r).2.1.1
  have unit := cycle.2.2.1 H' c a e ph ca ((row a).mpr am_refl)
  refine ⟨c,rc,nc,⟨scale c _ rc ph,unit,
    section_scale (R:=T') (F:=H') (G:=H') fixed,
    ⟨V',vk,section_scale (R:=V') (F:=H') (G:=H') held,comp⟩,
    _,scale c _ rc pi,section_scale (R:=R') (F:=I') (G:=H') ih,
    particle_tripod_perpendicular w kc lp two three all ph pi hi rc⟩,?_⟩
  intro b rb other
  obtain ⟨d,ba,_⟩ := am_total w rb a
  have hit := cycle.2.2.1 H' b a d ph ba ((row a).mpr am_refl)
  obtain ⟨_,_,same⟩ := cycle.2.1 _ other.1
  have de := am_trans ((same d).mp hit) (am_rev ((same e).mp other.2.1))
  exact (am_cancel w na (aq_comm w ba ra) (aq_comm w ca ra)).mpr de

#print axioms particle_tripod_normalize
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
