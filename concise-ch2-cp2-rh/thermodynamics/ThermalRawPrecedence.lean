import ThermalObservedExtrema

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

/-- The two counts need only be comparable. Their difference
    reconstructs the intervening steps and the later peak. -/
theorem thermal_stage_extension (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {E' H' : X → Prop} (run : RetentionAfter Q e o K L (SameRow Q o) i E')
    (after : RetentionAfter Q e o K L (SameRow Q o) j H')
    (top : RadiusPeak Q e o E' x m) (high : RadiusPeak Q e o H' y n)
    (ij : ro_less Q e o i j) :
    (∀ b, E' b → H' b) ∧ ro_less Q e o m n ∧
    ∃ g W', RetentionAfter Q e o K L E' g W' ∧ ¬ SameRow Q g o ∧
      (∀ z, W' z ↔ H' z) ∧ RadiusPeak Q e o W' y n := by
  obtain ⟨g,cg,ng,ig⟩ := (roc_gap w (thermal_retention_count run) (thermal_retention_count after)).mp ij
  obtain ⟨W',step⟩ := thermal_retention_exists K L E' cg
  have agree := thermal_retention_unique w (thermal_retention_add w run step j ig) j H' after am_refl
  have high' : RadiusPeak Q e o W' y n :=
    ⟨(agree y).mpr high.1,high.2.1,fun z t hz => high.2.2 z t ((agree z).mp hz)⟩
  obtain ⟨keep,z,q',_,top',_,_,_,grow⟩ := thermal_retention_growth w k' l' top step
  have mn := thermal_strict_weak w (grow ng).1 (high'.2.2 z q' top'.1 top'.2.1)
  exact ⟨fun z hz => (agree z).mp (keep z hz),mn,g,W',step,ng,agree,high'⟩

/-- Does any retained row answer the other collection's nearest
    contact? This single question about Q orders the two collections
    before any choice of modes, entropy or ratio readings. -/
theorem thermal_contact_precedence (w : rw_marked Q e o f M D P)
    (ee : Q e e) (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {E' H' : X → Prop} (run : RetentionAfter Q e o K L (SameRow Q o) i E')
    (after : RetentionAfter Q e o K L (SameRow Q o) j H')
    (top : RadiusPeak Q e o E' x m) (high : RadiusPeak Q e o H' y n)
    (near : NearestContact Q e o E' z p) (least : NearestContact Q e o H' v q) :
    (ro_less Q e o i j ↔ ¬ ∃ a, E' a ∧ Q a v) ∧
    (ro_less Q e o i j ↔ (∀ a, E' a → H' a) ∧ ∃ a, H' a ∧ ¬ E' a) := by
  have forward := thermal_stage_extension w k' l' run after top high
  have reflect : (∃ a, H' a ∧ ¬ E' a) → ro_less Q e o i j := by
    rintro ⟨a,ha,miss⟩
    rcases ro_total w (ro_self w (roc_nonnegative w (thermal_retention_count run)))
        (ro_self w (roc_nonnegative w (thermal_retention_count after))) with same|ij|ji
    · exact (miss ((thermal_retention_unique w run _ _ after same a).mpr ha)).elim
    · exact ij
    exact (miss ((thermal_stage_extension w k' l' after run high top ji).1 a ha)).elim
  have absent : ro_less Q e o i j → ¬ ∃ a, E' a ∧ Q a v := by
    rintro ij ⟨a,ea,av⟩
    obtain ⟨cm,nm,_,_,_,mp⟩ := thermal_observed_extrema w ee k' l' run top near
    have nq := (thermal_observed_extrema w ee k' l' after high least).2.2.2.2.2
    have qp := thermal_contact_order w ⟨roc_nonnegative w cm,nm⟩ (forward ij).2.1 mp nq
    exact ro_strict w (thermal_strict_weak w qp (near.2.2 a v q ea av least.2.1)) am_refl
  obtain ⟨a,ha,av⟩ := least.1
  have fresh : (¬ ∃ b, E' b ∧ Q b v) → ∃ b, H' b ∧ ¬ E' b :=
    fun miss => ⟨a,ha,fun ea => miss ⟨a,ea,av⟩⟩
  exact ⟨⟨absent,fun no => reflect (fresh no)⟩,
    ⟨fun ij => ⟨(forward ij).1,fresh (absent ij)⟩,fun inc => reflect inc.2⟩⟩

#print axioms thermal_stage_extension
#print axioms thermal_contact_precedence
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
