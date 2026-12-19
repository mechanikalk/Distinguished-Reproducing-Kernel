import RHIncidenceLine

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {K L : X → X → X → Prop}

variable {α : Type} {I : α → Prop} {F : (α → X → Prop) → X → Prop}
variable {R : (α → X) → (α → X) → Prop}
variable {φ ψ ρ σ : α → X}

/-- Retain the particular witnesses of GraphNull so they can be tested
    against other members of the very same relation. -/
def HPMode (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (d : X) {α : Type} (I : α → Prop) (F : (α → X → Prop) → X → Prop)
    (R : (α → X) → (α → X) → Prop) (φ ρ : α → X) : Prop :=
  R φ ρ ∧ (∃ i, I i ∧ ¬ SameRow Q (φ i) o) ∧
    ∀ ψ σ, R ψ σ → F (fun i => GraphPair Q e o K L d (ρ i) (φ i) (σ i) (ψ i)) o

theorem hp_mode_iff : GraphNull Q e o K L d I F R ↔
    ∃ φ ρ, HPMode Q e o K L d I F R φ ρ := Iff.rfl

/-- Split a mixed reading into the two ordinary pairings. There is no
    restriction on the four tables or on the number of tested entries. -/
theorem hp_mixed (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (dd : am_mul Q e o d d z) (idx : IndexSum Q o I F)
    (terms : F (fun i => GraphPair Q e o K L d (ρ i) (φ i) (σ i) (ψ i)) t) :
    ∃ A m B, F (fun i => ap_value Q e o (ρ i) (σ i)) A ∧
      F (fun i => ap_value Q e o (φ i) (ψ i)) m ∧
      am_mul Q e o z m B ∧ IntrinsicSum Q A B t := by
  have grp := an_group w
  have rz := am_closed w dd (ad_axis w dd)
  refine idx (fun _ F => ∀ t,
    F (fun i => GraphPair Q e o K L d (ρ i) (φ i) (σ i) (ψ i)) t →
      ∃ A m B, F (fun i => ap_value Q e o (ρ i) (σ i)) A ∧
        F (fun i => ap_value Q e o (φ i) (ψ i)) m ∧
        am_mul Q e o z m B ∧ IntrinsicSum Q A B t) ?_ ?_ t terms
  · intro l h
    change l = o at h
    subst l
    exact ⟨o,o,o,rfl,rfl,
      am_zero_right w rz,(grp.reversible.toProbeSum.zero (ra_origin w) o).1⟩
  rintro J G i ih _ t ⟨l,r,prev,last,add⟩
  obtain ⟨a,m,b,pa,pm,zm,ab⟩ := ih l prev
  obtain ⟨c,rr,_⟩ := ap_total w (ρ i) (σ i)
  obtain ⟨n,ff,_⟩ := ap_total w (φ i) (ψ i)
  obtain ⟨v,zn,_⟩ := am_total w rz n
  have cv := (graph_pair_iff w k' l' dd rr ff zn).mp last
  obtain ⟨A,ac⟩ := grp.reversible.toProbeSum.total a c
  obtain ⟨M',mn⟩ := grp.reversible.toProbeSum.total m n
  obtain ⟨B,zM,_⟩ := am_total w rz M'
  exact ⟨A,M',B,⟨a,c,pa,rr,ac⟩,⟨m,n,pm,ff,mn⟩,zM,
    raq_medial w ab cv ac (ag_distrib w mn zm zn zM) add⟩

/-- Reversing the two tables conjugates the full pairing. -/
theorem hp_reverse (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (one : F (fun i => ap_value Q e o (φ i) (ψ i)) x)
    (two : F (fun i => ap_value Q e o (ψ i) (φ i)) y) : am_star Q e o x y := by
  refine idx (fun _ G => ∀ x y, G (fun i => ap_value Q e o (φ i) (ψ i)) x →
    G (fun i => ap_value Q e o (ψ i) (φ i)) y → am_star Q e o x y) ?_ ?_ x y one two
  · intro a b ha hb
    cases ha
    cases hb
    exact am_star_zero
  rintro _ _ _ ih _ _ _ ⟨p,q,hp,hq,pq⟩ ⟨r,s,hr,hs,rs⟩
  exact ap_star_add w (ih p r hp hr) (aq_star w hq hs) pq rs

#print axioms HPMode
#print axioms hp_mode_iff
#print axioms hp_mixed
#print axioms hp_reverse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
