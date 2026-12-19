import HTAction

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d g h i j k m n p q r u v x y z : X}

variable {K L : X → X → X → Prop}

variable {α : Type} {I : α → Prop} {F : (α → X → Prop) → X → Prop}
variable {R : (α → X) → (α → X) → Prop}
variable {φ ψ ρ σ : α → X}

variable {A B C E G J N P' S : X × (α → X)}
variable {U V W Y Z : (X × (α → X)) × (X × (α → X))}

/-- A zero sum of squared lengths has no live entry, even when several
    different names represent the origin. -/
theorem ht_mass (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (p : F (fun j => ap_value Q e o (φ j) (φ j)) m) :
    ro_real_square Q e o m ∧ (SameRow Q m o ↔ ∀ j, I j → SameRow Q (φ j) o) := by
  have grp := an_group w
  refine idx (fun S G => ∀ t, G (fun j => ap_value Q e o (φ j) (φ j)) t →
    ro_real_square Q e o t ∧ (SameRow Q t o ↔ ∀ j, S j → SameRow Q (φ j) o)) ?_ ?_ m p
  · intro t ht
    cases ht
    exact ⟨ro_zero,fun _ _ h => h.elim,fun _ => am_refl⟩
  rintro S G i ih _ t ⟨a,b,ha,hb,ab⟩
  obtain ⟨pa,test⟩ := ih a ha
  have pb := ro_diag w hb
  refine ⟨ro_add w pa pb ab,?_,?_⟩
  · intro to' j hj
    have split := ro_proper w pa pb ((ag_rows w am_refl am_refl to').mp ab)
    rcases hj with old|rfl
    · exact test.mp split.1 j old
    exact (ah_anisotropic w hb).mp split.2
  intro all
  have ao := test.mpr (fun j hj => all j (.inl hj))
  have bo := (ah_anisotropic w hb).mpr (all i (.inr rfl))
  exact grp.single ((ag_rows w ao bo am_refl).mp ab)
    ((grp.reversible.toProbeSum.zero (ra_origin w) o).1)

theorem ht_positive (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (p : HTRead Q e o F A A t) : ro_real_square Q e o t := by
  obtain ⟨m,c,k,xy,ac,mul,km⟩ := p
  exact ro_product w (rr_norm w ac mul) (ht_mass (φ:=A.2) w idx xy).1 km

/-- Keep the unscaled input. Its length survives even when the
    displacement and the entire response are blank. -/
theorem ht_live (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (live : ∃ j, I j ∧ ¬ SameRow Q (φ j) o) (rb : Aligned Q e B.1) :
    ∃ t, HTPair Q e o F ((e,φ),B) ((e,φ),B) t ∧ ¬ SameRow Q t o := by
  obtain ⟨j,hj,nx⟩ := live
  obtain ⟨m,mm⟩ := index_total (u':=fun l => ap_value Q e o (φ l) (φ l)) w idx
    (fun l _ => by
      obtain ⟨m,h,_⟩ := ap_total w (φ l) (φ l)
      exact ⟨m,h⟩)
  obtain ⟨n,nn⟩ := ht_read_total (A:=B) (B:=B) w idx rb rb
  obtain ⟨t,mn⟩ := (an_group w).reversible.toProbeSum.total m n
  obtain ⟨pm,test⟩ := ht_mass (φ:=φ) w idx mm
  refine ⟨t,⟨m,n,ht_unit_read (φ:=φ) (ψ:=φ) mm w am_one_left,nn,mn⟩,?_⟩
  intro blank
  exact nx (test.mp (ro_proper w pm (ht_positive w idx nn)
    ((ag_rows w am_refl am_refl blank).mp mn)).1 j hj)

/-- If a table is blank on all tested coordinates, every first-slot
    multiple pairs to the blank row. -/
theorem ht_blank (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (blank : ∀ j, I j → SameRow Q (φ j) o)
    (h : HTRead Q e o F (a,φ) B t) : SameRow Q t o := by
  obtain ⟨m,c,k,one,_,_,km⟩ := h
  refine (am_zero w km).mpr (.inr ?_)
  refine idx (fun S G => (∀ j, S j → SameRow Q (φ j) o) →
    ∀ m, G (fun j => ap_value Q e o (φ j) (B.2 j)) m → SameRow Q m o) ?_ ?_ blank m one
  · intro _ t eq
    cases eq
    exact am_refl
  rintro S G i ih _ all t ⟨u,v,pu,pv,uv⟩
  have uo := ih (fun j hj => all j (.inl hj)) u pu
  have vo := ap_unique w (ap_compat w pv (all i (.inr rfl)) am_refl am_refl) (ap_zero w (B.2 i))
  exact am_trans (am_rev ((rc_add_zero w vo).mp uv)) uo

#print axioms ht_mass
#print axioms ht_positive
#print axioms ht_live
#print axioms ht_blank
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
