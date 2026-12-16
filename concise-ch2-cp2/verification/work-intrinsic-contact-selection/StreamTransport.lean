import StreamPair
import StreamUnit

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

open CycleForms PhaseGrowth

/-- For arbitrary direction maps the two mixed slides and the paired
    compact table force reciprocal partners, and conversely. -/
theorem paired_directions (d e : Pt F → Pt F) :
    ((∀ v w y, compact (d v) (boost w y) = boost v (compact (d w) y)) ∧
     (∀ v w y, compact (e v) (boost w y) = boost v (compact (e w) y)) ∧
     (∀ v w, compactPoint (d v) (e w) = compactPoint v w)) ↔
    ∃ a b : F, a† = -a ∧ b† = -b ∧ a*b = -𝟙 ∧
      (∀ v, d v = sm a v) ∧ (∀ v, e v = sm b v) := by
  constructor
  · rintro ⟨s,t,h⟩
    obtain ⟨a,sa,da⟩ := (shift_iff _).mp s
    obtain ⟨b,sb,eb⟩ := (shift_iff _).mp t
    refine ⟨a,b,sa,sb,(paired_iff sa).mp ?_,da,eb⟩
    intro v w
    rw [←da,←eb,h]
  rintro ⟨a,b,sa,sb,eq,da,eb⟩
  refine ⟨(shift_iff _).mpr ⟨a,sa,da⟩,(shift_iff _).mpr ⟨b,sb,eb⟩,?_⟩
  intro v w
  rw [da,eb]
  exact (paired_tables sb eq v w).1

/-- Reciprocal partners can be made on the original state already.
    They need not coincide. Radial uniqueness plays no role here. -/
theorem finite_partners (rep : Reproducing F) :
    ∃ a b : F, a† = -a ∧ b† = -b ∧ a*b = -𝟙 ∧
      (∀ v w, compactPoint (sm a v) (sm b w) = compactPoint v w ∧
        negPoint (sm a v) (sm b w) = negPoint v w) ∧
      (∀ v w y, compact (sm a v) (compact (sm b w) y) = act (-𝟙) (boost v (boost w y))) := by
  obtain ⟨v,k,sk,norm⟩ := skew_diagonal rep
  have inv := inv_data v
  have sb := (weighted_shift sk norm inv.1).1
  have eq : k*(k*invDiag v) = -𝟙 := by
    rw [sk,mul_neg] at norm
    rw [←inv.2.2.2,←norm,neg_mul,neg_neg,mulA]
  exact ⟨k,_,sk,sb,eq,paired_tables sb eq,paired_product sk sb eq⟩

/-- A single sequence of paired transports. At each stage the
    two-slot identities are genuine equalities on the original field.
    Both sequences represent one and the same limiting turn. -/
theorem transport_columns (uniq : Range.Unique (Entries (compactPoint (F:=F))))
    (rep : Reproducing F) :
    ∃ A B : Nat → F, JointTail A B ∧
      (∀ n, (A n)† = -(A n) ∧ (B n)† = -(B n) ∧ A n*B n = -𝟙 ∧
        (∀ v w, compactPoint (sm (A n) v) (sm (B n) w) = compactPoint v w ∧
          negPoint (sm (A n) v) (sm (B n) w) = negPoint v w) ∧
        (∀ v w y, compact (sm (A n) v) (boost w y) = boost v (compact (sm (A n) w) y)) ∧
        (∀ v w y, compact (sm (A n) v) (compact (sm (B n) w) y) =
          act (-𝟙) (boost v (boost w y)))) ∧
      JointTail (fun n => A n*A n) (fun _ => -𝟙) ∧
      JointTail (fun n => A n*(A n)†) (fun _ => 𝟙) := by
  obtain ⟨v,k,sk,norm⟩ := skew_diagonal rep
  obtain ⟨both,each,sq⟩ := skew_columns uniq sk norm
  refine ⟨_,_,both,?_,sq,tail_unit (fun n => (each n).1) sq⟩
  intro n
  obtain ⟨sa,sb,eq⟩ := each n
  exact ⟨sa,sb,eq,paired_tables sb eq,shift sa,paired_product sa sb eq⟩

#print axioms paired_directions
#print axioms finite_partners
#print axioms transport_columns
end Concise.FieldModel.SectionLimit
