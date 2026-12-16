import BalanceSkew

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.SectionBalance
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast ClaudeModel.SixPhase
variable {F : Type} [Fld F] {p q u v l m t w k : F} {a b c d x y z : F}

open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

open Probes (Entries)

open NativeIncidencePlane (Grid)

/-- Coordinates read back with the actual link relation of the cubic. -/
theorem cubic_grid (a b : F) :
    Grid (Links (Entries (compactPoint (F:=F)))) pe pf (a,𝟘) (b,𝟘) (a,b) := by
  have eq := (ReflectionExamples.model_frame F).2
  obtain ⟨ra,rb,h,x,y,⟨ce,cf⟩,r,i,j⟩ := model_grid a b
  exact ⟨(eq.radial _ _).mp ra,(eq.radial _ _).mp rb,(eq.same _ _ _).mp h,x,y,
    ⟨(eq.same _ _ _).mp ce,(eq.same _ _ _).mp cf⟩,(eq.radial _ _).mp r,
    (eq.same _ _ _).mp i,(eq.same _ _ _).mp j⟩

/-- Exact first and last readings. The middle one records the full
    cubic of the defect, with no linearization. -/
theorem skew_cells (sk : k† = -k) :
    let K := Entries (compactPoint (F:=F))
    let Q := Links K
    let x : Pt F := (𝟙,-k)
    let z : Pt F := (-k,𝟙)
    let y : Pt F := (k,𝟙)
    let u : Pt F := (-𝟙,k)
    x ≠ po ∧ Cycle.Exchange Q pe pf x z ∧ Cycle.Plane Q pe pf po x y ∧
      Cycle.Plane Q pe pf po y u ∧ K x z pe ∧ K u z pe ∧
      K y z (cu (𝟙 + (𝟙 + -(k*k†))),𝟘) := by
  intro K Q x z y u
  have add := gap_plus (model_tests F) (ReflectionExamples.model_frame F).2
  have neg (a b : F) (eq : a+b=𝟘) :
      NativeIncidencePlane.Plus Q pe pf (a,𝟘) (b,𝟘) po :=
    (add _ _ _).mp ((model_plus_iff a b _).mpr (pair_eq eq.symm rfl))
  refine ⟨fun e => Fld.one_ne_zero (F:=F) (congrArg Prod.fst e),
    ⟨_,_,cubic_grid 𝟙 (-k),cubic_grid (-k) 𝟙⟩,
    ⟨_,_,_,cubic_grid 𝟙 (-k),neg (-k) k (neg_add _),cubic_grid k 𝟙⟩,
    ⟨_,_,_,cubic_grid k 𝟙,neg 𝟙 (-𝟙) (addN _),cubic_grid (-𝟙) k⟩,?_,?_,?_⟩
  · change compactPoint x z=pe
    have h0 : h x z=𝟘 := by dsimp only [x,z,h]; rw [cjN,cj1,sk]; fring
    exact pair_eq (show cu (𝟙+h x z)=𝟙 by rw [h0,add0,cu,mul1,mul1]) rfl
  · change compactPoint u z=pe
    have h0 : h u z=𝟘 := by dsimp only [u,z,h]; rw [cjN,cj1,sk]; fring
    exact pair_eq (show cu (𝟙+h u z)=𝟙 by rw [h0,add0,cu,mul1,mul1]) rfl
  change compactPoint y z=_
  have h0 : h y z=𝟙 + -(k*k†) := by dsimp only [y,z,h]; rw [cjN,cj1]; fring
  exact pair_eq (congrArg cu (congrArg (fun t : F => 𝟙+t) h0)) rfl

#print axioms cubic_grid
#print axioms skew_cells
end Concise.FieldModel.SectionBalance
