import ScriptSquare
import ScriptCover
import ScriptRatio
import ScriptDown

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 6500000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptLimit
open Concise.NativeIncidenceDiagram (NormGraph)
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Numeral Plus Times Difference Opposite Conjugate)
open _root_.Concise.NativeIncidenceDiagram.PencilMoves (zero_axis product_axis)
open Seed Direction Generation Continuity AreaLaw
open MotionTest Fibres ContactsTest Readings Probes
variable {X : Type} {Q : X → X → Prop} {e f i : X}

variable {o a r s w : X} {K : X → X → X → Prop}

/-- The one-sided ratio test from ModComplete needs only the endpoint of a
    printed relation. A uniform function selecting samples is unnecessary. -/
theorem ratio_root (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (h : Basis.Basic Q e f i) (g : Flow.Continuity Q e f i)
    (fa : Adjoint Q e f a a) (aa : Times Q e f a a r)
    (ratio : ∃ z d U, Flow.At Q e i U z ∧ NormGraph Q e f z d ∧ Times Q e f r d s) (sum : Plus Q e f r s w) :
    ∃ b, Adjoint Q e f b b ∧ Times Q e f b b w := by
  obtain ⟨_,_,_,lim,nx,rd⟩ := ratio
  obtain ⟨_,_,xc⟩ := code_from_at h lim
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨_,inc⟩ := ops.sum_exists p.origin (.inl rfl) (norm_output nx)
  obtain ⟨_,cu,uu⟩ := square_step h g xc nx inc
  have fu := (conjugate_iff p anc).mp cu
  obtain ⟨_,au⟩ := p.product fa.radial fu.radial
  obtain ⟨_,rt⟩ := p.product (product_axis aa) inc.1
  have eq := ops.single p.origin (p.left_dist inc (p.unit_right (product_axis aa)) rd rt) sum
  exact ⟨_,fa.product p fu au (ab au),eq ▸ square_combine p (unit_central ab) fu aa uu au (ab au) rt⟩

theorem graph_roots (d : DualTests Q e f o) (gen : Generator Q e i)
    (h : Basis.Basic Q e f i) (closed : Flow.GraphClosed Q e i)
    (cover : ∀ x y, Radial Q e x → Radial Q e y → Q x y →
      (∃ U, Flow.At Q e i U x) ∨ (∃ U, Flow.At Q e i U y)) :
    RootCell.FixedRoots Q e f := by
  have p := d.1.geometry.spine
  have anc := d.1.geometry.anchor
  have ab : Abelian Q e f := dilation_order p anc d.2
  have g := (code_graph_iff h).mp closed
  have phase : AxialPhase Q e f o i := generator_phase p anc ab gen
  rintro w ⟨x,y,adj,mul⟩
  obtain ⟨a,b,ax⟩ := cartesian_exists p ab phase adj.radial
  obtain ⟨_,_,k,_⟩ := ax.norm_value p
  obtain ⟨_,ay,xy⟩ := ax.norm p ab phase k
  obtain rfl := adjoint_unique p adj ay
  obtain rfl := p.incidence.rays.single mul xy
  obtain ⟨r,s,aa,bb,sum⟩ := k
  have na : NormGraph Q e f a r := ⟨_,adjoint_conjugate p anc ax.realPart,aa⟩
  have nb : NormGraph Q e f b s := ⟨_,adjoint_conjugate p anc ax.imagPart,bb⟩
  rcases ScriptLimit.ratio_cases h cover na nb with first|second
  · exact ratio_root p anc ab h g ax.realPart aa first sum
  exact ratio_root p anc ab h g ax.imagPart bb second
    ((Seed.moves p.incidence p.moves).commute p.origin sum)

/-- A script reproduced on the returned table supplies self-adjoint
    square roots of all norms on the original carrier. -/
theorem script_roots (p : Repeat.Law K e f o) : RootCell.FixedRoots (Links K) e f := by
  obtain ⟨j,gj⟩ := flag_generator p
  have d := ((Repeat.criterion K).mp p).1.source.diagonal.tests
  obtain ⟨h,c⟩ := flag_graph p gj
  exact (flag_roots d).mp (graph_roots (flag_tests d) gj h c (flag_coverage p gj))

#print axioms ratio_root
#print axioms graph_roots
#print axioms script_roots
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptLimit
