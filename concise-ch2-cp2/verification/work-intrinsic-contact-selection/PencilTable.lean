import PencilEdge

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

/-- Composition retains any existing table after multiplication
    by the explicitly computed diagonal factor. -/
theorem edge_compose (pos : Design.Positive A) (law : Design.AverageLaw compactPoint A)
    (ret : slice A (fun z => across z*(across z)†) = 𝟘)
    (G : Pt F → Pt F → F) (x y : Pt F) :
    slice A (fun z =>
      let m := pointOn x y (z*z)
      G x m * G m y) = two*(G x x + G y y)*G x y := by
  refine (edge_eval pos law ret x y (fun m => G x m * G m y)).trans ?_
  xring

/-- The cyclic product on all old comparisons reduces to the single
    opposed pair. Only the original table appears in the cycle. -/
theorem edge_zeros (pos : Design.Positive A) (law : Design.AverageLaw compactPoint A) :
    (let W := fun x y : Pt F => (compactPoint x y).1 * (compactPoint y x).1
     ∀ x y, W x y = 𝟘 → slice A (fun z =>
       let m := pointOn x y (z*z)
       W x m * W m y) = 𝟘) ↔
    slice A (fun z => across z*(across z)†) = 𝟘 := by
  constructor
  · intro all
    have eq := all pe (-𝟙,𝟘) (by dsimp only; rw [opposed]; exact zero_mul _)
    obtain ⟨M,p,e,_⟩ := slice_atoms pos law
    refine (e _).symm.trans ((agree p _ _ ?_).trans ((e _).trans eq))
    intro z _
    dsimp only
    rw [edge_axis,compact_reverse pe (z*z,𝟘),compact_reverse (z*z,𝟘) (-𝟙,𝟘)]
    unfold across
    xring
  intro ret W x y old
  exact (edge_compose pos law ret W x y).trans (by rw [old,mul_zero])

/-- Retaining only zeros also fixes the full diagonal normalization. -/
theorem edge_table (pos : Design.Positive A) (law : Design.AverageLaw compactPoint A) :
    (let W := fun x y : Pt F => (compactPoint x y).1 * (compactPoint y x).1
     ∀ x y, slice A (fun z =>
       let m := pointOn x y (z*z)
       W x m * W m y) = two*(W x x + W y y)*W x y) ↔
    slice A (fun z => across z*(across z)†) = 𝟘 := by
  constructor
  · intro all
    apply (edge_zeros pos law).mp
    intro W x y zero
    exact (all x y).trans (show two*(W x x + W y y)*W x y = 𝟘 by rw [zero,mul_zero])
  intro ret W
  exact edge_compose pos law ret W

/-- No new intermediate point is visible in this particular reading.
    This statement does not concern growth of the underlying space. -/
theorem edge_support (pos : Design.Positive A) (law : Design.AverageLaw compactPoint A)
    (ret : slice A (fun z => across z*(across z)†) = 𝟘)
    (x y : Pt F) (z : F) (live : slice A (atRatio z) ≠ 𝟘) :
    pointOn x y (z*z) = x ∨ pointOn x y (z*z) = y := by
  obtain ⟨M,p,e,atoms⟩ := slice_atoms pos law
  have pow := (across_iff z).mp ((atoms across).mp ret z live)
  rcases square_cases (pow.trans (mul1 _).symm) with a|a
  · rw [a]
    exact .inl (edge_ends x y).1
  rw [a]
  exact .inr (edge_ends x y).2

/-- The all-pairs formulation does not mention angular rules, signed
    incidence, adjoints, roots, or support size on the left. -/
theorem table_selection (F : Type) [Fld F] :
    (∃ A : (Pt F → F) → F, Design.Positive A ∧ Design.AverageLaw compactPoint A ∧
      (let W := fun x y : Pt F => (compactPoint x y).1 * (compactPoint y x).1
       ∀ x y, slice A (fun z =>
         let m := pointOn x y (z*z)
         W x m * W m y) = two*(W x x + W y y)*W x y)) ↔
    ∃ d : Pt F → Pt F, CycleForms.Compatible d := by
  refine Iff.trans ?_ (pencil_selection F)
  constructor
  · rintro ⟨A,pos,law,ret⟩
    exact ⟨A,pos,law,(edge_table pos law).mp ret⟩
  rintro ⟨A,pos,law,ret⟩
  exact ⟨A,pos,law,(edge_table pos law).mpr ret⟩

#print axioms edge_compose
#print axioms edge_zeros
#print axioms edge_table
#print axioms edge_support
#print axioms table_selection
end Concise.FieldModel.AngularRead
