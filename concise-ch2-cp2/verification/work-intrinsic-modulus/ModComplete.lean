import GrowthCells

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Plus Times)
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidenceDiagram (NormGraph)
open PencilMoves (product_axis)
namespace RootCell
variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i a r s w : X}

/-- A reached quotient d between two squared coordinates gives a
    self-adjoint root of their sum by scaling the root of 1+d. -/
theorem ratio_root (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (h : Three Q e f i) (g : Flow.Continuity Q e f i)
    (fa : Adjoint Q e f a a) (aa : Times Q e f a a r)
    (ratio : RatioStep Q e f i r s) (sum : Plus Q e f r s w) :
    ∃ b, Adjoint Q e f b b ∧ Times Q e f b b w := by
  obtain ⟨_,_,⟨_,lim⟩,nx,rd⟩ := ratio
  obtain ⟨_,_,xc⟩ := Flow.to_arrive h lim
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨_,inc⟩ := ops.sum_exists p.origin (.inl rfl) (norm_output nx)
  obtain ⟨_,cu,uu⟩ := Flow.square_step h g xc nx inc
  have fu := (conjugate_iff p anc).mp cu
  obtain ⟨_,au⟩ := p.product fa.radial fu.radial
  obtain ⟨_,rt⟩ := p.product (product_axis aa) inc.1
  have eq := ops.single p.origin (p.left_dist inc (p.unit_right (product_axis aa)) rd rt) sum
  exact ⟨_,fa.product p fu au (ab au),eq ▸ square_combine p (unit_central ab) fu aa uu au (ab au) rt⟩

/-- The Cartesian decomposition expresses a norm as a sum of two
    fixed squares. Contact supplies a reached ratio in one of the
    two orders, even when one or both coordinates vanish. -/
theorem complete_roots (law : ReturnsAt K e f o) (full : Basis.Full (Links K) e f i) :
    ∀ w, SquareValue (Links K) e f w →
      ∃ b, Adjoint (Links K) e f b b ∧ Times (Links K) e f b b w := by
  obtain ⟨p,anc,ab,_⟩ := Release.geometry law
  obtain ⟨h,closed⟩ := Flow.ready_iff.mp (Basis.full_iff.mp full)
  have g := (Flow.graph_iff h).mp closed
  have phase : AxialPhase (Links K) e f o i :=
    (phase_image_iff p anc).mp (same_origin_support h p.sweep p.origin).2.2.1
  rintro w ⟨x,y,adj,mul⟩
  obtain ⟨a,b,ax⟩ := cartesian_exists p ab phase adj.radial
  obtain ⟨_,_,k,_⟩ := ax.norm_value p
  obtain ⟨_,ay,xy⟩ := ax.norm p ab phase k
  obtain rfl := adjoint_unique p adj ay
  obtain rfl := p.incidence.rays.single mul xy
  obtain ⟨r,s,aa,bb,sum⟩ := k
  have na : NormGraph (Links K) e f a r := ⟨_,adjoint_conjugate p anc ax.realPart,aa⟩
  have nb : NormGraph (Links K) e f b s := ⟨_,adjoint_conjugate p anc ax.imagPart,bb⟩
  rcases ratio_cases h na nb with first|second
  · exact ratio_root p anc ab h g ax.realPart aa first sum
  exact ratio_root p anc ab h g ax.imagPart bb second
    ((Seed.moves p.incidence p.moves).commute p.origin sum)

#print axioms ratio_root
#print axioms complete_roots
end RootCell
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
