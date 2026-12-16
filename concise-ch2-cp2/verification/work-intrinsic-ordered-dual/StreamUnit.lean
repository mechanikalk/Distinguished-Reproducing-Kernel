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

theorem tail_unit (sk : ∀ n, (f n)† = -(f n))
    (sq : JointTail (fun n => f n*f n) (fun _ => -𝟙)) :
    JointTail (fun n => f n*(f n)†) (fun _ => 𝟙) := by
  apply tail_replace (tail_neg sq)
  · intro n
    dsimp only
    rw [sk,mul_neg]
  exact fun _ => neg_neg _

/-- Select the diagonal and skew scalar before either index is known.
    Form the two products in the original field at every stage. -/
theorem skew_columns (uniq : Range.Unique (Entries (compactPoint (F:=F))))
    {v : Pt F} (sk : k† = -k) (norm : k*k† = (compactPoint v v).1) :
    let A := fun n => k*(limitsAt (invDiag v) n).2
    let B := fun n => k*(limitsAt (invDiag v) n).1
    JointTail A B ∧ (∀ n, (A n)† = -(A n) ∧ (B n)† = -(B n) ∧ A n*B n = -𝟙) ∧
    JointTail (fun n => A n*A n) (fun _ => -𝟙) := by
  intro A B
  have eq : k*k = -𝟙*(compactPoint v v).1 := by
    rw [sk,mul_neg] at norm
    rw [←norm,neg_mul,one_mul,neg_neg]
  refine ⟨tail_mul (tail_const k) (tail_columns uniq v),?_,scaled_square (v:=v) uniq eq⟩
  intro n
  refine ⟨(weighted_shift sk norm (lower_cone v n)).1,
    (weighted_shift sk norm (upper_cone v n)).1,?_⟩
  calc
    _ = k*k*((limitsAt (invDiag v) n).1*(limitsAt (invDiag v) n).2) := by unfold A B; fring
    _ = -𝟙 := by rw [eq,(slope_facts (inv_data v).1 n).2.2.2.2.2,mulA,(inv_data v).2.2.2,mul1]

theorem phase_descends (uniq : Range.Unique (Entries (compactPoint (F:=F))))
    {v : Pt F} (norm : k*k† = (compactPoint v v).1) :
    (∃ a, JointTail (fun n => k*(limitsAt (invDiag v) n).2) (fun _ => a)) ↔
    ∃ p, Between (invDiag v) p := by
  constructor
  · rintro ⟨a,hit⟩
    have nk : k≠𝟘 := fun e => diag_live v (norm.symm.trans (by rw [e,zero_mul]))
    refine ⟨Fld.inv k*a,(lower_descends uniq v _).mp ?_⟩
    apply tail_replace (tail_mul (tail_const (Fld.inv k)) hit)
    · intro n
      dsimp only
      rw [←mulA,mulC (Fld.inv k),mulI nk,one_mul]
    exact fun _ => rfl
  rintro ⟨p,hit⟩
  exact ⟨k*p,tail_mul (tail_const k) (tail_between uniq hit)⟩

#print axioms tail_unit
#print axioms skew_columns
#print axioms phase_descends
end Concise.FieldModel.SectionLimit
