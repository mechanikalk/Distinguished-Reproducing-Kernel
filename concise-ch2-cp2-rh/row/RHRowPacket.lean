import RHRowCycle
import RHRowClassify

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B R S N T : X → X → Prop}
variable {U V : X → X → X → Prop}

/-- The same four lifts and the same tree gauge work for all three
    chords. The datum supplies the marked frame and separation. The
    domain conditions refer only to the four points being evaluated. -/
theorem row_packet (h : Concise.ContactInput.datum Q) :
    ∃ e o K L, rax_solution Q e K L ∧ Origin Q o ∧
      hs_member K L (∀ (ι : Type) (Y : ι → X × X) (α β γ δ : ι) (sign : Bool),
      let F := hs_form Q e o sign
      let E (i j : ι) := F (Y i) (Y j)
      let G := GramCross Q e o sign
      let C := RowCycle Q e o α β γ δ
      let D := RowCycle Q e o α β δ γ
      let spoke (i : ι) (A : X × X) (p : X) :=
        (∃ k, NormAt Q e o k e ∧ hs_smul Q e o k (Y i) A) ∧ F (Y α) A p ∧ ro_positive Q e o p
      let chord (A B : X × X) (p q : X) :=
        ∃ b s t, F A B b ∧ F B (Y α) q ∧ am_mul Q e o p b s ∧ am_mul Q e o s q t ∧
          ∀ u, EndpointPhase Q e o b u ↔ EndpointPhase Q e o t u
      (∀ i, Aligned Q e (Y i).1) → ¬ E α β o → ¬ E α γ o → ¬ E α δ o →
      (∃ A B H p q r, spoke β A p ∧ spoke γ B q ∧ spoke δ H r ∧
        chord A B p q ∧ chord A H p r ∧ chord B H q r) ∧
      (∃ x y, C E x ∧ D E y ∧
        (∀ r, G (Y α) (Y β) (Y γ) (Y δ) r ↔ ¬ SameRow Q y o ∧ am_mul Q e o r y x) ∧
        ∀ A B H J i j k l, ¬ SameRow Q i o → ¬ SameRow Q j o →
          ¬ SameRow Q k o → ¬ SameRow Q l o →
          hs_smul Q e o i (Y α) A → hs_smul Q e o j (Y β) B →
          hs_smul Q e o k (Y γ) H → hs_smul Q e o l (Y δ) J →
          ∀ r, G A B H J r ↔ ¬ SameRow Q y o ∧ am_mul Q e o r y x) ∧
      (¬ E α α o → ¬ E β β o → ¬ E γ γ o → ¬ E δ δ o → ¬ E β γ o → ¬ E β δ o →
        ∃ x y, CycleProduct Q e o sign Y C x ∧ CycleProduct Q e o sign Y D y ∧
          ¬ SameRow Q x o ∧ ¬ SameRow Q y o ∧
          ∀ r, G (Y α) (Y β) (Y γ) (Y δ) r ↔ am_mul Q e o r y x)) := by
  obtain ⟨e,K,L,s,pin⟩ := hs_exact_criterion.mp h
  obtain ⟨o,_,_,_,_,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  refine ⟨e,o,K,L,s,ra_origin w,(hs_member_rule s _).mp ?_⟩
  intro ι Y α β γ δ sign F E G C D spoke chord ha ab ac ad
  refine ⟨?_,row_gram w sign Y α β γ δ ha ac ad ab,fun aa bb cc dd bc bd =>
    row_normalized w sign Y α β γ δ ha aa bb cc dd ab ac ad bc bd⟩
  have choose (i : ι) (live : ¬ E α i o) : ∃ A p, spoke i A p := by
    obtain ⟨a,edge⟩ := hs_total w sign (ha α) (ha i) (Y α).2 (Y i).2
    obtain ⟨p,k,A,pos,norm,_,scale,first,_⟩ := spoke_gauge (A₁:=Y α) (A₂:=Y i) w pin edge
      (fun z => live ((hs_zero w edge).mp z))
    exact ⟨A,p,⟨k,norm,scale⟩,first,pos⟩
  obtain ⟨A,p,pa⟩ := choose β ab
  obtain ⟨B,q,pb⟩ := choose γ ac
  obtain ⟨H,r,ph⟩ := choose δ ad
  have read {i j : ι} {U V : X × X} {p q : X} (u : spoke i U p) (v : spoke j V q) :
      chord U V p q :=
    row_chord (A₁:=Y α) (A₂:=U) (A₃:=V) w pin u.2.1 v.2.1 u.2.2 v.2.2
  exact ⟨A,B,H,p,q,r,pa,pb,ph,read pa pb,read pa ph,read pb ph⟩

#print axioms row_packet
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
