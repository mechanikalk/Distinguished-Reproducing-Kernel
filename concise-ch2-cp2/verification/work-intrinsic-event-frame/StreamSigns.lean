import StreamSquare

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.SectionLimit
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast ClaudeModel.SixPhase
variable {F : Type} [Fld F] {p q u v l m t w k : F} {a b c d x y z : F}

open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

open Probes (Entries)
open SectionBalance
variable {r s f g j l₁ l₂ : Nat → F}

open PhaseGrowth

/-- A positive root of the square of a fixed scalar determines its sign. -/
theorem fixed_signs (uniq : Range.Unique (Entries (compactPoint (F:=F))))
    (all : ∀ v : Pt F, ∃ p, Between (invDiag v) p) :
    ∀ x : F, x†=x → Cone x ∨ Cone (-x) := by
  intro x fx
  obtain ⟨p,hp,sq⟩ := (table_balance_iff uniq).mp all (x*x) (cone_sq fx)
  rcases Fld.dec (x + -p) 𝟘 with e|ne
  · exact Or.inl ((neg_inj (neg_unique e)) ▸ hp)
  have eq : -x=p := by
    apply mul_cancel ne
    calc
      _ = (x + -p)*p + (p*p + -(x*x)) := by fring
      _ = _ := by rw [sq,addN,add0]
  exact Or.inr (eq.symm ▸ hp)

/-- A fixed root can be oriented into the cone exactly when one of
    its two signs lies there. -/
theorem signed_meeting {v : Pt F} (sq : p*p=invDiag v)
    (sign : Cone p ∨ Cone (-p)) : ∃ q, Between (invDiag v) q := by
  obtain ⟨hq,small,nq,_⟩ := inv_data v
  rcases sign with pos|neg
  · exact ⟨p,root_enclosed hq small nq pos sq⟩
  exact ⟨-p,root_enclosed hq small nq neg ((show -p * -p=p*p by fring).trans sq)⟩

/-- Descent of all compact lower columns forces both a complex
    structure and totality of the norm order on the fixed field. -/
theorem descent_selection (uniq : Range.Unique (Entries (compactPoint (F:=F))))
    (rep : Reproducing F) :
    (∀ v : Pt F, ∃ p : F, JointTail (fun n => (limitsAt (invDiag v) n).2) (fun _ => p)) ↔
      ComplexOverFixed F ∧ (∀ x : F, x†=x → Cone x ∨ Cone (-x)) := by
  constructor
  · intro desc
    have all : ∀ v : Pt F, ∃ p, Between (invDiag v) p := by
      intro v
      obtain ⟨p,hp⟩ := desc v
      exact ⟨p,(lower_descends uniq v p).mp hp⟩
    exact ⟨balance_complex uniq rep all,fixed_signs uniq all⟩
  rintro ⟨cx,sign⟩ v
  obtain ⟨p,fp,sq⟩ := (fixed_readout F).mp ((complex_iff F).mp cx).1 v
  obtain ⟨q,hq⟩ := signed_meeting sq (sign p fp)
  exact ⟨q,(lower_descends uniq v q).mpr hq⟩

theorem column_descent :
    (∀ v : Pt Euclid.Complex, ∃ p : Euclid.Complex,
      JointTail (fun n => (limitsAt (invDiag v) n).2) (fun _ => p)) ∧
    ComplexOverFixed Euclid.Complex ∧
      (∀ x : Euclid.Complex, x†=x → Cone x ∨ Cone (-x)) := by
  obtain ⟨uniq,rep,_,all⟩ := all_columns
  have desc : ∀ v : Pt Euclid.Complex, ∃ p : Euclid.Complex,
      JointTail (fun n => (limitsAt (invDiag v) n).2) (fun _ => p) := by
    intro v
    obtain ⟨p,hit,_⟩ := all v
    exact ⟨p,(lower_descends uniq v p).mpr hit⟩
  exact ⟨desc,(descent_selection uniq rep).mp desc⟩

/-- A fixed root at the marked point exists but neither sign belongs
    to the norm cone, even with a central phase and reproduction. -/
theorem phase_without_totality :
    ∃ (D : Type) (_ : Fld D),
      Range.Unique (Entries (compactPoint (F:=D))) ∧ ComplexOverFixed D ∧ Reproducing D ∧
      Replies (𝟙 : D) ∧
      (¬ ∃ p : D, JointTail (fun n => (limitsAt (invDiag (pe : Pt D)) n).2) (fun _ => p)) ∧
      (∃ x : D, x†=x ∧ x*x=invDiag (pe : Pt D) ∧ ¬ Cone x ∧ ¬ Cone (-x)) := by
  obtain ⟨D,inst,uniq,cx,rep,reply,bad⟩ := phase_without_meeting
  obtain ⟨x,fx,sq⟩ := (fixed_readout D).mp ((complex_iff D).mp cx).1 pe
  refine ⟨D,inst,uniq,cx,rep,reply,?_,x,fx,sq,fun h => bad (signed_meeting sq (.inl h)),
    fun h => bad (signed_meeting sq (.inr h))⟩
  rintro ⟨p,hit⟩
  exact bad ⟨p,(lower_descends uniq pe p).mp hit⟩

#print axioms fixed_signs
#print axioms signed_meeting
#print axioms descent_selection
#print axioms column_descent
#print axioms phase_without_totality
end Concise.FieldModel.SectionLimit
