import RowsEntry

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.PolarLift
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast
open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open NativeIncidencePlane (Radial Grid Origin Plus Times)
open PhaseGrowth FrameBridge Rows RowsGraph EventFrame
open Probes (Entries)
open ClaudeModel.CycleForms ClaudeModel.SixPhase

variable {F : Type} [Fld F] {a b c u t w z : F} {x y : Pt F}

/-- Normalize the sum of two rays of equal length. Only the
    antipodal case requires the independent quarter-turn. -/
theorem polar_half_sum (unit : u*u†=𝟙) (live : 𝟙+u ≠ 𝟘)
    (roots : ∀ z : F, ∃ b : F, b†=b ∧ b*b=z*z†) :
    ∃ c : F, c*c†=𝟙 ∧ c*c=u := by
  let a := 𝟙+u
  obtain ⟨b,hb,sq⟩ := roots a
  have nb : b ≠ 𝟘 := by
    intro k
    exact mul_ne live (cj_ne live) (sq.symm.trans (by rw [k,zero_mul]))
  have inv := mulI nb
  have real := self_conj_inv hb inv
  have norm : (a*Fld.inv b)*(a*Fld.inv b)†=𝟙 := by
    rw [cjM,real]
    calc
      _ = (a*a†)*(Fld.inv b*Fld.inv b) := by fring
      _ = (b*Fld.inv b)*(b*Fld.inv b) := by rw [←sq]; fring
      _ = 𝟙 := by rw [inv,mul1]
  have eq : u*a†=a := by
    unfold a
    rw [cjA,cj1,mulD,unit,mul1,addC]
  refine ⟨_,norm,?_⟩
  calc
    _ = (u*a†*Fld.inv b)*(a*Fld.inv b) := by rw [eq]
    _ = u*((a*Fld.inv b)*(a*Fld.inv b)†) := by rw [cjM,real]; fring
    _ = u := by rw [norm,mul1]

/-- A unit half of the ratio of conjugate readings normalizes
    the original reading, including its adjoint sign. -/
theorem polar_half_ratio (na : a≠𝟘)
    (half : ∀ u : F, u*u†=𝟙 → ∃ c : F, c*c†=𝟙 ∧ c*c=u) :
    ∃ b : F, b†=b ∧ b*b=a*a† := by
  let u := a† * Fld.inv a
  have h : a*u=a† := by
    calc
      _ = a†*(a*Fld.inv a) := by unfold u; fring
      _ = a† := by rw [mulI na,mul1]
  have unit : u*u†=𝟙 := by
    apply mul_cancel (mul_ne na (cj_ne na))
    calc
      _ = (a*u)*(a*u)† := by rw [cjM a u]; fring
      _ = a*a†*𝟙 := by rw [h,cjJ,mulC a†,mul1]
  obtain ⟨c,n,s⟩ := half u unit
  have fixed : (a*c)†=a*c := by
    calc
      _ = (a*u)*c† := by rw [cjM,h]
      _ = a*c*(c*c†) := by rw [←s]; fring
      _ = a*c := by rw [n,mul1]
  refine ⟨_,fixed,?_⟩
  calc
    _ = a*(a*(c*c)) := by fring
    _ = a*a† := by rw [s,h]

theorem polar_half_iff (F : Type) [Fld F] :
    (∀ u : F, u*u†=𝟙 → ∃ c : F, c*c†=𝟙 ∧ c*c=u) ↔ ComplexOverFixed F := by
  constructor
  · intro half
    have roots : ∀ a : F, ∃ b : F, b†=b ∧ b*b=a*a† := by
      intro a
      rcases Fld.dec a 𝟘 with rfl|na
      · exact ⟨𝟘,cj0,by rw [cj0]⟩
      exact polar_half_ratio na half
    obtain ⟨i,_,sq⟩ := half (-𝟙) (by fring)
    exact from_four ((stable_iff F).mpr roots) ((four_phase F).mpr ⟨i,sq⟩)
  rintro ⟨E,inst,real,f,iso⟩ u unit
  obtain ⟨st,four⟩ := from_coordinates real iso
  rcases Fld.dec (𝟙+u) 𝟘 with z|live
  · obtain ⟨i,sq⟩ := (four_phase F).mp four
    exact ⟨i,by rw [forced_skew sq,mul_neg,sq,neg_neg],sq.trans (neg_unique z).symm⟩
  exact polar_half_sum unit live ((stable_iff F).mp st)

#print axioms polar_half_sum
#print axioms polar_half_ratio
#print axioms polar_half_iff
end Concise.FieldModel.PolarLift
