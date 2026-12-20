import ThermalPairHistory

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

/-- Exactly the same rows are reached from the lone unit by
    paired replacement as from the blank by retaining the old rows.
    A row seen after i retentions is present by i paired evaluations
    unless it is blank, in which case three evaluations suffice. -/
theorem thermal_pair_union (w : rw_marked Q e o f M D P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    ∀ z, ReachedRows Q e o K L z ↔ ∃ n U', PairedAfter Q e o K L n U' ∧ U' z := by
  intro z
  have compare : ∀ i A', PairedAfter Q e o K L i A' →
      ∃ j W', IntrinsicSum Q i e j ∧ RetentionAfter Q e o K L (SameRow Q o) j W' ∧
        ∀ a, W' a ↔ A' a ∨ SameRow Q o a := by
    intro i A' run
    obtain ⟨B',out,agree,_⟩ := thermal_pair_history w ee kc lp run
    obtain ⟨j,W',ij,full,cover,_⟩ := thermal_output_history w ee kc lp out
    exact ⟨j,W',ij,full,fun a => (cover a).trans (agree a)⟩
  constructor
  · rintro ⟨i,V',ret,hz⟩
    obtain ⟨A',run⟩ := thermal_pair_after K L (thermal_retention_count ret)
    obtain ⟨j,W',ij,full,cover⟩ := compare i A' run
    have old := (thermal_retention_unique w full j _ (thermal_retention_step ret ij)
      am_refl z).mpr (.inl hz)
    rcases (cover z).mp old with hit|zero
    · exact ⟨i,A',run,hit⟩
    let F := PairedOutputs Q e o K L
    have plus := (an_group w).reversible.toProbeSum.total
    obtain ⟨r,two⟩ := plus e e
    obtain ⟨s,three⟩ := plus r e
    have first : IntrinsicSum Q o e e := an_swap w ((rc_add_zero w am_refl).mpr am_refl)
    refine ⟨s,F (F (F (SameRow Q e))),?_,
      (thermal_pair_blank w ee kc lp (U':=SameRow Q e) am_refl).2 z zero⟩
    intro R' start next
    exact next _ _ _ (next _ _ _ (next _ _ _ (start o am_refl) first) two) three
  rintro ⟨i,A',run,hit⟩
  obtain ⟨j,W',_,ret,cover⟩ := compare i A' run
  exact ⟨j,W',ret,(cover z).mpr (.inl hit)⟩

#print axioms thermal_pair_union
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
