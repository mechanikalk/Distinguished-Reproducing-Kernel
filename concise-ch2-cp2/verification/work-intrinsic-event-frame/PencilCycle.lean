import PencilSigned

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 15000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.AngularRead
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast ClaudeModel.SixPhase
variable {F : Type} [Fld F] {S : F → Prop} {L : (F → F) → F} {a b c d x y z : F}

open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

variable {A : (Pt F → F) → F} {B : (P3 F → F) → F}

theorem compact_reverse (x y : Pt F) :
    (compactPoint y x).1 = ((compactPoint x y).1)† := by
  change cu (𝟙 + h y x) = (cu (𝟙 + h x y))†
  have e : h y x = (h x y)† := by xring [h]
  rw [e]
  xring [cu]

/-- Keeping the old zero after insertion of any second pair of
    comparisons is equivalent to retaining just the reversed pair.
    The two products use the very same intermediate direction. -/
theorem pencil_cycle (pos : Design.Positive A) (law : Design.AverageLaw compactPoint A) :
    (∀ x y : Pt F, slice A (fun z => across z *
      ((compactPoint x (z*z,𝟘)).1 * (compactPoint (z*z,𝟘) y).1)) = 𝟘) ↔
    slice A (fun z => across z*(across z)†) = 𝟘 := by
  obtain ⟨M,p,e,live⟩ := slice_atoms pos law
  constructor
  · intro keep
    refine (e _).symm.trans ((agree p _ _ ?_).trans
      ((e _).trans (keep (-𝟙,𝟘) pe)))
    intro z _
    rw [compact_reverse (z*z,𝟘) (-𝟙,𝟘),compact_reverse pe (z*z,𝟘)]
    unfold across
    rw [cjM,mulC ((compactPoint (z*z,𝟘) (-𝟙,𝟘)).1)†]
  intro ret x y
  refine (e _).symm.trans ((agree p _ (fun _ => 𝟘) ?_).trans (null_sample p))
  intro z nz
  rw [(live across).mp ret z nz,zero_mul]

/-- The signed condition forces the same functional on every chart
    satisfying it, regardless of orientation or of the original nodes. -/
theorem pencil_unique {C : (Pt F → F) → F}
    (pa : Design.Positive A) (la : Design.AverageLaw compactPoint A)
    (pc : Design.Positive C) (lc : Design.AverageLaw compactPoint C)
    (ra : slice A (fun z => across z*(across z)†) = 𝟘)
    (rc : slice C (fun z => across z*(across z)†) = 𝟘) (f : F → F) :
    slice A f = slice C f := by
  obtain ⟨i,sq,_,_,a⟩ := (pencil_rule pa la).mp ra
  obtain ⟨j,eq,_,_,b⟩ := (pencil_rule pc lc).mp rc
  rw [a f,b f]
  rcases square_cases (sq.trans eq.symm) with e|e
  · rw [e]
  rw [e,neg_neg]
  xring

#print axioms compact_reverse
#print axioms pencil_cycle
#print axioms pencil_unique
end Concise.FieldModel.AngularRead
