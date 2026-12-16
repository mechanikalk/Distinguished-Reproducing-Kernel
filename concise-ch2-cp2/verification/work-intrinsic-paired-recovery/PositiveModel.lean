import PositiveModelCells

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.PositiveModel
open ClaudeModel ClaudeModel.Fld
open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open NativeIncidencePlane (Plus Times)
open Probes (Entries)
open Positive

variable {F : Type} [Fld F]
variable {L M : Pt F → Pt F → Pt F → Prop} {A B : (Pt F → F) → F}
local notation "Kt" => (Entries (compactPoint (F:=F)))

/- The two inductions keep exact graph agreement as an invariant. The same
   mixture reads every point pair, including those away from the marks. -/
theorem positive_model_encode (p : Design.Positive A) :
    ∃ L, positive_mix Kt pe pf L ∧
      ∀ x y t, L x y t ↔ (A (fun z => (compactPoint x z).1 * (compactPoint z y).1),𝟘) = t := by
  refine p (fun B => ∃ L, positive_mix Kt pe pf L ∧
    ∀ x y t, L x y t ↔ (B (fun z => (compactPoint x z).1 * (compactPoint z y).1),𝟘) = t) ?_ ?_ ?_
  · intro z
    exact ⟨_,fun _ leaf _ _ => leaf z,positive_model_atom z⟩
  · rintro B C ⟨L,mix,g⟩ ⟨M,nix,k⟩
    exact ⟨_,fun P ev add scale => add L M (mix P ev add scale) (nix P ev add scale),
      positive_model_add g k⟩
  rintro a B ⟨L,mix,g⟩
  have w := (positive_model_square ((a*a†,𝟘) : Pt F)).mpr ⟨a,rfl⟩
  exact ⟨_,fun P ev add scale => scale _ L w (mix P ev add scale),positive_model_scale a g⟩

theorem positive_model_decode (mix : positive_mix Kt pe pf L) :
    ∃ A, Design.Positive A ∧ ∀ x y t, L x y t ↔ (A (fun z => (compactPoint x z).1 * (compactPoint z y).1),𝟘) = t := by
  refine mix (fun M => ∃ A, Design.Positive A ∧
    ∀ x y t, M x y t ↔ (A (fun z => (compactPoint x z).1 * (compactPoint z y).1),𝟘) = t) ?_ ?_ ?_
  · intro z
    exact ⟨fun f => f z,fun _ leaf _ _ => leaf z,positive_model_atom z⟩
  · rintro M N ⟨A,p,g⟩ ⟨B,q,k⟩
    exact ⟨fun f => A f + B f,
      fun P ev add scale => add A B (p P ev add scale) (q P ev add scale),
      positive_model_add g k⟩
  rintro w M val ⟨A,p,g⟩
  obtain ⟨a,rfl⟩ := (positive_model_square w).mp val
  exact ⟨fun f => a*a† * A f,fun P ev add scale => scale a A (p P ev add scale),
    positive_model_scale a g⟩

theorem positive_model_iff (F : Type) [Fld F] :
    positive_return (Entries (compactPoint (F:=F))) pe pf ↔ PhaseGrowth.Reproducing F := by
  constructor
  · rintro ⟨L,mix,agree⟩
    obtain ⟨A,p,read⟩ := positive_model_decode mix
    exact ⟨A,p,fun x y => ((read x y _).mp ((agree x y _).mp rfl)).symm⟩
  rintro ⟨A,p,law⟩
  obtain ⟨L,mix,read⟩ := positive_model_encode p
  refine ⟨L,mix,fun x y t => Iff.trans ?_ (read x y t).symm⟩
  exact ⟨fun e => (law x y).symm.trans e,fun e => (law x y).trans e⟩

theorem positive_model_return (rep : PhaseGrowth.Reproducing F) :
    positive_return Kt pe pf := (positive_model_iff F).mpr rep

#print axioms positive_model_encode
#print axioms positive_model_decode
#print axioms positive_model_iff
#print axioms positive_model_return
end Concise.FieldModel.PositiveModel
