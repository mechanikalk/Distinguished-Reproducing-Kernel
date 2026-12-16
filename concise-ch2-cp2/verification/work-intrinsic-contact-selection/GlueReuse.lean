import GlueResolution
import GlueTriangle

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
variable {X Y Z U V W : Pt F} {M N : Pt F → Pt F → Prop}

/-- At a retained point, continue two old incident zeros together.
    If their endpoints were linked, reuse their images on that link.
    No diagonal, temperature, or scalar condition occurs in this rule. -/
def Reuse {T : Type} (K L : T → T → T) (o : T) (M : T → T → Prop) (X U : T) :=
  Candidate K L o X U ∧ ∀ Y Z, K X Y=o → K X Z=o →
    ∃ V W, M Y V ∧ M Z W ∧ K U V=o ∧ K U W=o ∧ (K Y Z=o → K V W=o)

theorem reuse_update
    (carry : ∀ X U, M X U → Reuse compactPoint negPoint po M X U)
    (X U : Pt F) (m : M X U) : Update compactPoint negPoint po M X U := by
  have h := carry X U m
  refine ⟨h.1,?_⟩
  intro Y xy
  obtain ⟨V,_,mv,_,edge,_⟩ := h.2 Y Y xy xy
  exact ⟨V,mv,edge⟩

/-- The only simultaneous test needed beyond continuation along single
    links is one old triangle. It may be distant from the starting cell. -/
theorem one_triangle (step : ∀ X U, M X U → Update compactPoint negPoint po M X U)
    (old : compactPoint X Y=po ∧ compactPoint Y Z=po ∧ compactPoint Z X=po)
    (joint : ∀ U, M X U → ∃ V W, M Y V ∧ M Z W ∧
      compactPoint U V=po ∧ compactPoint V W=po ∧ compactPoint W U=po)
    {P T : Pt F} (cell : M P T) :
    ∃ a : F, a*a = -𝟙 ∧ a† = -a ∧ T=sm a P ∧
      CycleForms.Compatible (sm a) ∧ (∀ D, D≠po → M D (sm a D)) := by
  obtain ⟨a,b,_,_,sa,_,_,e,all⟩ := orbit_pair step cell
  have nx := edge_live old.1
  have mx := (all X nx).1
  obtain ⟨V,W,mv,mw,uv,vw,wu⟩ := joint _ mx
  have cx := (step _ _ mx).1
  obtain ⟨i,sq,_,u,_,_,h⟩ := triangle_rigidity old ⟨uv,vw,wu⟩
    cx.2.2.1 (step _ _ mv).1.2.2.1 (step _ _ mw).1.2.2.1 cx.2.2.2
  obtain rfl := scalar_on_live nx u
  exact ⟨a,sq,sa,e,h,fun D nd => (all D nd).1⟩

theorem reuse_turn (carry : ∀ X U, M X U → Reuse compactPoint negPoint po M X U)
    (cell : M X U) :
    ∃ a : F, a*a = -𝟙 ∧ a† = -a ∧ U=sm a X ∧
      CycleForms.Compatible (sm a) ∧ (∀ Y, Y≠po → M Y (sm a Y)) := by
  obtain ⟨P,T,S,old⟩ := compact_triangle F
  refine one_triangle (reuse_update carry) old ?_ cell
  intro D md
  obtain ⟨V,W,mv,mw,dv,dw,last⟩ := (carry _ _ md).2 T S old.1 (edge_swap old.2.2)
  exact ⟨V,W,mv,mw,dv,last old.2.1,edge_swap dw⟩

theorem copy_branch (nx : X≠po) (sa : a† = -a) (sq : a*a= -𝟙)
    (all : ∀ Y, Y ≠ po → M Y (sm a Y)) : Reuse compactPoint negPoint po M X (sm a X) := by
  have na : a≠𝟘 := fun z => neg_one_ne_zero (sq.symm.trans (by rw [z,zero_mul]))
  refine ⟨candidate_read.mpr ⟨nx,a,na,sa,rfl⟩,?_⟩
  intro Y Z xy xz
  exact ⟨_,_,all Y (edge_live (edge_swap xy)),all Z (edge_live (edge_swap xz)),
    (preserve sq sa X Y).trans xy,(preserve sq sa X Z).trans xz,
    fun yz => (preserve sq sa Y Z).trans yz⟩

#print axioms Reuse
#print axioms reuse_update
#print axioms one_triangle
#print axioms reuse_turn
#print axioms copy_branch
end Concise.FieldModel.SectionGlue
