import GrowthCells

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
namespace RootCell
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Plus Times)
open PencilMoves (product_axis zero_axis)
open Concise.FieldModel.PhaseGrowth (SymmetricReturn)
open Probes (Entries)

variable {X : Type} {Q : X → X → Prop} {K : X → X → X → Prop}
variable {e f o x y z a b c d r s t u v m w k : X}

/-- Every norm admits a square root fixed by the recovered adjoint. -/
def FixedRoots (Q : X → X → Prop) (e f : X) :=
  ∀ w, SquareValue Q e f w → ∃ b, Adjoint Q e f b b ∧ Times Q e f b b w

/-- A quotient of fixed squares is again a fixed square. -/
theorem root_ratio (p : Spine Q e f o) (ab : Abelian Q e f)
    (wk : Times Q e f w k d) (nk : ¬ Origin Q k)
    (fu : Adjoint Q e f u u) (uu : Times Q e f u u d)
    (fv : Adjoint Q e f v v) (vv : Times Q e f v v k) :
    ∃ b, Adjoint Q e f b b ∧ Times Q e f b b w := by
  have nv : ¬ Origin Q v := by
    intro zero
    obtain rfl := p.pin zero
    exact nk ((p.incidence.rays.single vv (p.times_zero_left fv.1)).symm ▸ p.origin)
  obtain ⟨b,rb,bv,_⟩ := p.divide_right fv.1 nv fu.1
  obtain ⟨c,bc⟩ := adjoint_exists p rb
  obtain ⟨_,vc⟩ := p.product fv.1 bc.1
  obtain rfl := adjoint_unique p (bc.product p fv bv vc) fu
  obtain rfl := p.cancel_right nv (ab vc) bv
  obtain ⟨_,bb⟩ := p.product rb rb
  exact ⟨_,bc,p.cancel_right nk (product_rectangle p ab bb vv bv bv uu) wk ▸ bb⟩

#print axioms FixedRoots
#print axioms root_ratio
end RootCell
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
