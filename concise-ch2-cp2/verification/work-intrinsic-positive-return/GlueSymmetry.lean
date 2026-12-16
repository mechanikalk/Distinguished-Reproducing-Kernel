import GlueCandidate

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.SectionGlue
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast ClaudeModel.SixPhase
variable {F : Type} [Fld F] {p q u v l m t w k : F} {a b c d x y z : F}

open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

open Probes (Entries)
open SectionBalance SectionLimit CycleForms PhaseGrowth
open NativeIncidencePlane (Radial)
variable {X Y Z U V W : Pt F}

/-- Reversing both inner comparisons leaves the pole condition unchanged. -/
theorem reverse_pole (hit : negPoint (compactPoint U X) (negPoint U X)=po) :
    negPoint (compactPoint X U) (negPoint X U)=po := by
  have sk := (nested_pole U X).mp hit
  apply (nested_pole X U).mpr
  rw [PhaseGrowth.swap X U,←PhaseGrowth.swap U X,sk,neg_neg]

/-- A symmetry may reverse the order of both tables. Surjectivity
    lets a shared neighbour be pulled back to the original rows. -/
theorem candidate_invariant {g : Pt F → Pt F} (onto : ∀ z, ∃ w, g w=z)
    (sym : (∀ x y, compactPoint (g x) (g y)=compactPoint x y ∧
        negPoint (g x) (g y)=negPoint x y) ∨
      (∀ x y, compactPoint (g x) (g y)=compactPoint y x ∧
        negPoint (g x) (g y)=negPoint y x))
    {X U : Pt F} (c : Candidate compactPoint negPoint po X U) :
    Candidate compactPoint negPoint po (g X) (g U) := by
  have keep (x y : Pt F) : Q (g x) (g y) ↔ Q x y := by
    refine (zero_cell _ _).symm.trans ?_
    rcases sym with h|h
    · rw [(h x y).1]
      exact zero_cell x y
    rw [(h x y).1]
    exact (zero_cell y x).trans ⟨Q_symm,Q_symm⟩
  have live {x : Pt F} (nx : x≠po) : g x≠po := by
    obtain ⟨y,xy⟩ := nbr nx
    exact fun e => not_Q_po (g y) (e ▸ (keep x y).mpr xy)
  obtain ⟨nx,nu,r,hit⟩ := c
  refine ⟨live nx,live nu,radial_cell.mpr ?_,?_⟩
  · rcases radial_cell.mp r with e|no
    · exact .inl (congrArg g e)
    refine .inr ?_
    rintro ⟨z,xz,uz⟩
    obtain ⟨w,rfl⟩ := onto z
    exact no ⟨w,(keep X w).mp xz,(keep U w).mp uz⟩
  rcases sym with h|h
  · rw [(h U X).1,(h U X).2]
    exact hit
  rw [(h U X).1,(h U X).2]
  exact reverse_pole hit

theorem conjugate_tables (F : Type) [Fld F] :
    let g := fun x : Pt F => (x.1†,x.2†)
    (∀ z, ∃ w, g w=z) ∧ (∀ x y, compactPoint (g x) (g y)=compactPoint y x ∧
      negPoint (g x) (g y)=negPoint y x) := by
  intro g
  refine ⟨fun z => ⟨g z,pair_eq (cjJ z.1) (cjJ z.2)⟩,?_⟩
  intro x y
  have eq : h (g x) (g y)=h y x := by dsimp only [h,g]; fring
  constructor
  · unfold compactPoint
    rw [eq]
  unfold negPoint kkMinus
  rw [hyperbolic_chart,hyperbolic_chart,eq]

/-- The set of candidates is invariant, but at the first mark every
    individual candidate fails the fixed-point test. -/
theorem candidate_unstable (c : Candidate compactPoint negPoint po pe U) :
    ¬ StableAt compactPoint negPoint pe U := by
  intro st
  obtain ⟨nx,a,na,sk,eq⟩ := candidate_read.mp c
  obtain ⟨b,fb,eb⟩ := axial_stable Fld.one_ne_zero st
  have e : a=b := scalar_on_live nx (eq.symm.trans eb)
  have k : a= -a := (show a†=a by rw [e,fb]).symm.trans sk
  exact one_ne_neg_one (mul_cancel na (by rw [mul1,mul_neg,mul1]; exact k))

#print axioms reverse_pole
#print axioms candidate_invariant
#print axioms conjugate_tables
#print axioms candidate_unstable
end Concise.FieldModel.SectionGlue
