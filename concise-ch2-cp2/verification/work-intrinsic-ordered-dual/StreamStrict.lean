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

/-- If two consecutive pairs have the same product and the new upper
    slope is the old mean, equality at the new stage forces equality
    at the preceding stage. -/
theorem strict_mean_step (gap : l≠u) (old : u*l=q) (next : a*b=q)
    (mean : a+a=u+l) : b≠a := by
  intro eq
  rw [eq] at next
  have nz : l + -u ≠ 𝟘 := fun z => gap (neg_inj (neg_unique z).symm)
  apply mul_ne nz nz
  calc
    _ = (u+l)*(u+l) + -(two*two*(u*l)) := by fring [two]
    _ = (a+a)*(a+a) + -(two*two*(a*a)) := by rw [mean,old,next]
    _ = 𝟘 := by fring [two]

/-- The two slopes at a nonunit diagonal never meet at any finite stage. -/
theorem strict_columns {v : Pt F} (hne : invDiag v ≠ 𝟙) (n : Nat) :
    (limitsAt (invDiag v) n).2 ≠ (limitsAt (invDiag v) n).1 := by
  have hq := (inv_data v).1
  induction n with
  | zero => rw [start_slopes]; exact hne
  | succ n ih =>
    exact strict_mean_step ih (slope_facts hq n).2.2.2.2.2
      (slope_facts hq (n+1)).2.2.2.2.2 (next_slope hq n)

/-- The compact diagonal at the marked point is eight. Its excess
    over one is a sum of norms with a nonzero summand. -/
theorem mark_nontrivial (F : Type) [Fld F] : invDiag (pe : Pt F) ≠ 𝟙 := by
  intro eq
  have k := (inv_data (pe : Pt F)).2.2.2
  rw [eq,mul1] at k
  change cu (𝟙+h (pe : Pt F) pe) = 𝟙 at k
  rw [h_pe] at k
  change two*two*two = (𝟙 : F) at k
  apply cone_strict (cone_one (F:=F)) (cone_join cone_two (cone_prod cone_two cone_two))
    Fld.one_ne_zero
  rw [show 𝟙+(two+two*two) = (two*two*two + -𝟙 : F) by fring [two],k,addN]

#print axioms strict_mean_step
#print axioms strict_columns
#print axioms mark_nontrivial
end Concise.FieldModel.SectionLimit
