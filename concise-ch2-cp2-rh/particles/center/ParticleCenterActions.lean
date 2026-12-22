import ParticleCenterForce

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

/-- Distinct scalars can agree on a point only at the origin.
    Apply scalar cancellation after matching the output rows. -/
theorem particle_center_separate (w : rw_marked Q e o f M D₀ P)
    (live : ¬ SameRow Q x o) (xy : am_mul Q e o a x y) (xz : am_mul Q e o b x z) :
    SameRow Q y z ↔ SameRow Q a b := by
  constructor
  · exact fun yz => particle_action_cancel w live (am_move w xy am_refl am_refl yz) xz
  exact fun same => am_congr w xy xz same am_refl

/-- A unit cube supplies a genuine central action on both tables.
    Its action on every cubic section is the identity. -/
theorem particle_center_suffices (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (cube : hs_cube Q e o a e) (eq : Equivalent R' (am_mul Q e o a)) :
    hs_central K R' ∧ hs_central L R' ∧
      ∀ H', PowerSpace Q e o K t H' → SectionMove R' H' H' := by
  obtain ⟨b,star,unit⟩ := sixth_norm w (z:=a) ⟨e,cube,am_one_left⟩
  have central := hs_phase_central w kc lp star unit eq
  have sol := rax_solution_iff.mpr (au_criterion.mpr ⟨o,f,M,D₀,P,w,kc,lp⟩)
  refine ⟨central,(hs_central_both sol R').mp central,?_⟩
  intro H' ph
  obtain ⟨i,aa,ai⟩ := cube
  have pow := rpow_succ (rpow_succ (rpow_one w (ad_axis w aa)) two aa) three ai
  have gain := particle_joint_scalar_gain w kc two three eq ph pow
  intro x y xy z
  exact (particle_factor_read w kc two three ph.1 (R':=R')).mpr
    (fun x y i j xy fi fj => am_congr w am_one_left (gain x y i j xy fi fj) am_refl am_refl) xy z

/-- The three graphs below are the full kernel of the action on cubic
    sections. Both tests on the left are sections already present. -/
theorem particle_center_classify (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (pair : PairResolution Q e o F' G')
    (pf : PowerSpace Q e o K e F') (pg : PowerSpace Q e o K e G')
    (pa : PowerSpace Q e o K r A') (pd : PowerSpace Q e o K t D') (pu : PowerSpace Q e o K t U')
    (fx : F' x e) (gx : G' x e) (dx : D' x e) (ux : U' x e)
    (ff : SectionProduct Q e o F' F' A') (fa : SectionProduct Q e o F' A' D')
    (ga : SectionProduct Q e o G' A' U')
    (roots : ∀ s, hs_cube Q e o s e ↔ SameRow Q s e ∨ SameRow Q s m ∨ SameRow Q s n) :
    ∀ R', (TableAction K R' ∧ SectionMove R' D' D' ∧ SectionMove R' U' U' ↔
      hs_central K R' ∧ hs_central L R' ∧
        ∀ H', PowerSpace Q e o K t H' → SectionMove R' H' H') ∧
      ((TableAction K R' ∧ ∀ H', PowerSpace Q e o K t H' → SectionMove R' H' H') ↔
        Equivalent R' (am_mul Q e o e) ∨ Equivalent R' (am_mul Q e o m) ∨
          Equivalent R' (am_mul Q e o n)) := by
  intro R'
  have force := particle_center_force w kc lp two three pair pf pg pa pd pu fx gx dx ux ff fa ga
    (R':=R')
  have lift : ∀ a b, Equivalent R' (am_mul Q e o a) → SameRow Q a b →
      Equivalent R' (am_mul Q e o b) := by
    intro a b eq ab x y
    exact (eq x y).trans ⟨fun h => am_move w h ab am_refl am_refl,
      fun h => am_move w h (am_rev ab) am_refl am_refl⟩
  constructor
  · constructor
    · rintro ⟨ck,d,u⟩
      obtain ⟨a,cube,eq⟩ := force ck d u
      exact particle_center_suffices w kc lp two three cube eq
    rintro ⟨ck,_,fix⟩
    exact ⟨ck.1,fix D' pd,fix U' pu⟩
  constructor
  · rintro ⟨ck,fix⟩
    obtain ⟨a,cube,eq⟩ := force ck (fix D' pd) (fix U' pu)
    rcases (roots a).mp cube with ae|am|an
    · exact .inl (lift a e eq ae)
    · exact .inr (.inl (lift a m eq am))
    exact .inr (.inr (lift a n eq an))
  have done : ∀ a, hs_cube Q e o a e → Equivalent R' (am_mul Q e o a) →
      TableAction K R' ∧ ∀ H', PowerSpace Q e o K t H' → SectionMove R' H' H' := by
    intro a cube eq
    obtain ⟨ck,_,fix⟩ := particle_center_suffices w kc lp two three cube eq
    exact ⟨ck.1,fix⟩
  rintro (eq|eq|eq)
  · exact done e ((roots e).mpr (.inl am_refl)) eq
  · exact done m ((roots m).mpr (.inr (.inl am_refl))) eq
  exact done n ((roots n).mpr (.inr (.inr am_refl))) eq

#print axioms particle_center_separate
#print axioms particle_center_suffices
#print axioms particle_center_classify
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
