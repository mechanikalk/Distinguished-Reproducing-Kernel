import PencilSelection
import PencilSupport
import PencilPair
import PencilLoss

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

open NativeIncidencePlane (Times)
open Probes (Entries)

/-- On the live ratios, multiply each axis point by itself using
    incidence. At least one of the two signed comparisons must then
    return the origin. The origin on the negative side is a pole. -/
theorem signed_test (pos : Design.Positive A) (law : Design.AverageLaw compactPoint A) :
    (∀ z : F, slice A (atRatio z) ≠ 𝟘 →
      ∀ u, Times Q pe pf (z,𝟘) (z,𝟘) u →
        Dual Q pe true pe u po ∨ Dual Q pe false u pe po) ↔
    slice A (fun z => across z*(across z)†) = 𝟘 := by
  obtain ⟨_,_,_,live⟩ := slice_atoms pos law
  exact ⟨fun h => (live across).mpr (fun z nz => (across_dual z).mpr (h z nz)),
    fun h z nz => (across_dual z).mp ((live across).mp h z nz)⟩

theorem signed_selection (F : Type) [Fld F] :
    (∃ A : (Pt F → F) → F, Design.Positive A ∧ Design.AverageLaw compactPoint A ∧
      ∀ z : F, slice A (atRatio z) ≠ 𝟘 →
        ∀ u, Times Q pe pf (z,𝟘) (z,𝟘) u →
          Dual Q pe true pe u po ∨ Dual Q pe false u pe po) ↔
    ∃ d : Pt F → Pt F, CycleForms.Compatible d := by
  refine Iff.trans ?_ (pencil_selection F)
  constructor
  · rintro ⟨A,p,h,g⟩
    exact ⟨A,p,h,(signed_test p h).mp g⟩
  rintro ⟨A,p,h,g⟩
  exact ⟨A,p,h,(signed_test p h).mpr g⟩

/-- Construct a live offending square with neither signed output zero.
    Ordinary return and history survive for the same table. -/
theorem signed_failure :
    ∃ (D : Type) (_ : Fld D) (A : (Pt D → D) → D) (z : D) (u : Pt D),
      let K := Entries (compactPoint (F:=D))
      Separation D ∧ Release.Expands K K ∧ History.Continues K pe pf po ∧
      Design.Positive A ∧ Design.AverageLaw compactPoint A ∧
      Angular (slice A) ∧ slice A across = 𝟘 ∧
      slice A (atRatio z) ≠ 𝟘 ∧ Times Q pe pf (z,𝟘) (z,𝟘) u ∧
      ¬ Dual Q pe true pe u po ∧ ¬ Dual Q pe false u pe po := by
  obtain ⟨D,inst,A,_,sep,exp,hist,pos,law,_,ang,zero,fail,_⟩ := pencil_loss
  obtain ⟨M,p,e,_⟩ := slice_atoms pos law
  obtain ⟨z,nz,ne⟩ := separate p (fun z => across z*(across z)†) (fun _ => 𝟘)
    (by rw [e,null_sample p]; exact fail)
  have bad : across z ≠ 𝟘 := fun b => ne (by rw [b,zero_mul])
  have no : ¬(Dual Q pe true pe (z*z,𝟘) po ∨ Dual Q pe false (z*z,𝟘) pe po) := by
    intro h
    apply bad
    apply (across_dual z).mpr
    intro u t
    obtain rfl := (model_times_iff z z u).mp t
    exact h
  exact ⟨D,inst,A,z,_,sep,exp,hist,pos,law,ang,zero,nz,model_times z z,
    fun a => no (.inl a),fun b => no (.inr b)⟩

#print axioms signed_test
#print axioms signed_selection
#print axioms signed_failure
end Concise.FieldModel.AngularRead
