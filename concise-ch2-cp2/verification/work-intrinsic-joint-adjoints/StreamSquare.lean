import StreamDescent
import StreamProduct
import StreamSlope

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

theorem tail_left (h : JointTail f g) : JointTail f f := tail_chain h (tail_flip h)

theorem tail_const_product (h : JointTail f (fun _ => a))
    (sq : JointTail (fun n => f n*f n) (fun _ => b)) : a*a=b :=
  tail_eq_const (tail_chain (tail_flip (tail_mul h h)) sq)

theorem tail_positive (norm : ∀ n, Cone (f n)) (hit : JointTail f (fun _ => p)) :
    Cone p := by
  have star : JointTail f (fun _ => p†) :=
    tail_replace (tail_star hit) (fun n => cone_fixed (norm n)) (fun _ => rfl)
  exact norm_tail_closed (tail_eq_const (tail_chain (tail_flip star) hit)) norm hit

/-- The opposite column can be used in one factor, where the
    product is constant even before taking the limit. -/
theorem lower_square (uniq : Range.Unique (Entries (compactPoint (F:=F)))) (v : Pt F) :
    JointTail (fun n => (limitsAt (invDiag v) n).2*(limitsAt (invDiag v) n).2)
      (fun _ => invDiag v) := by
  have h := tail_columns uniq v
  exact tail_replace (tail_mul (tail_left h) h) (fun _ => rfl)
    (fun n => (mulC _ _).trans (slope_facts (inv_data v).1 n).2.2.2.2.2)

theorem lower_descends (uniq : Range.Unique (Entries (compactPoint (F:=F)))) (v : Pt F) (p : F) :
    JointTail (fun n => (limitsAt (invDiag v) n).2) (fun _ => p) ↔
      Between (invDiag v) p := by
  obtain ⟨hq,small,nq,_⟩ := inv_data v
  exact ⟨fun hit => root_enclosed hq small nq (tail_positive (lower_cone v) hit)
    (tail_const_product hit (lower_square uniq v)), tail_between uniq⟩

theorem scaled_square (uniq : Range.Unique (Entries (compactPoint (F:=F)))) {v : Pt F}
    (eq : a*a=w*(compactPoint v v).1) :
    JointTail (fun n => (a*(limitsAt (invDiag v) n).2)*(a*(limitsAt (invDiag v) n).2))
      (fun _ => w) := by
  apply tail_replace (tail_mul (tail_const (a*a)) (lower_square uniq v))
  · intro n
    dsimp only
    fring
  intro n
  dsimp only
  rw [eq,mulA,(inv_data v).2.2.2,mul1]

#print axioms tail_left
#print axioms tail_const_product
#print axioms tail_positive
#print axioms lower_square
#print axioms lower_descends
#print axioms scaled_square
end Concise.FieldModel.SectionLimit
