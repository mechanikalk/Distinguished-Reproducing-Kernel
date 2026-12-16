import PencilLive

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

/-- The indicator of one direction, independent of inv at zero. -/
def atRatio (x z : F) := 𝟙 + -((z + -x)*inv (z + -x))

theorem atRatio_self (x : F) : atRatio x x = 𝟙 := by
  unfold atRatio
  rw [addN,zero_mul]
  xring

theorem atRatio_other (h : z ≠ x) : atRatio x z = 𝟘 := by
  unfold atRatio
  rw [mulI (show z + -x ≠ 𝟘 from fun e => h (sub_eq e)),addN]

theorem null_sample (p : Sampled S L) : L (fun _ => 𝟘) = 𝟘 := by
  exact p (fun M => M (fun _ => 𝟘) = 𝟘) (fun _ _ => rfl)
    (fun _ _ a b => by dsimp only; rw [a,b,add0])
    (fun _ _ _ a => by dsimp only; rw [a,mul_zero])

/-- A scalar has positive sample weight exactly on the live support.
    In particular this description does not depend on which sum
    represents the chart average. -/
theorem slice_atoms (pos : Design.Positive A) (law : Design.AverageLaw compactPoint A) :
    ∃ M, Sampled (fun z => slice A (atRatio z) ≠ 𝟘) M ∧
      (∀ f, M f = slice A f) ∧
      ∀ g : F → F, slice A (fun z => g z*(g z)†) = 𝟘 ↔
        ∀ z, slice A (atRatio z) ≠ 𝟘 → g z = 𝟘 := by
  obtain ⟨S,M,p,e,live⟩ := slice_live pos law
  have mem (z : F) : S z ↔ slice A (atRatio z) ≠ 𝟘 := by
    constructor
    · intro sz zero
      have n : M (fun t => atRatio z t * (atRatio z t)†) = 𝟘 := by
        refine (agree p _ (atRatio z) ?_).trans ((e _).trans zero)
        intro t _
        rcases Fld.dec t z with k|ne
        · rw [k,atRatio_self,cj1,mul1]
        rw [atRatio_other ne,zero_mul]
      have f := live _ n z sz
      rw [atRatio_self] at f
      exact one_ne_zero f
    intro nz
    obtain ⟨t,st,ne⟩ := separate p (atRatio z) (fun _ => 𝟘)
      (by rw [e,null_sample p]; exact nz)
    rcases Fld.dec t z with k|n
    · exact k ▸ st
    exact (ne (atRatio_other n)).elim
  refine ⟨M,enlarge p (fun z => (mem z).mp),e,?_⟩
  intro g
  constructor
  · exact fun zero z nz => live g ((e _).trans zero) z ((mem z).mpr nz)
  intro van
  refine (e _).symm.trans ((agree p _ (fun _ => 𝟘) ?_).trans (null_sample p))
  intro z sz
  rw [van z ((mem z).mp sz),zero_mul]

#print axioms atRatio
#print axioms atRatio_self
#print axioms atRatio_other
#print axioms null_sample
#print axioms slice_atoms
end Concise.FieldModel.AngularRead
