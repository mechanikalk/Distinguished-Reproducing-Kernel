import ReadingPeriodic
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l m j' q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {d g k s : X}

namespace Readings
open Probes
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

open NativeIncidenceDiagram (Relabel)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)

section
variable (p : Spine Q e f o) (r : Relabel Q Q) (re : r.send e=e)
include p r re

theorem rigid_mark (mark : Mark Q e x) : r.send x=x := by
  refine mark.induction (fun u => r.send u=u)
    (fun _ hz => (p.pin ((r.origin _).mp hz)).trans (p.pin hz).symm) ?_
  intro a b _ ih step
  have next := (map_plus r re _ _ _).mp step
  rw [ih,re] at next
  have add := p.incidence.projective_plus p.moves
  exact p.incidence.single p.moves ((add _ _ _).mp next) ((add _ _ _).mp step)

theorem rigid_positive (pos : Flow.Positive Q e x) : r.send x=x := by
  obtain ⟨_,_,⟨md,nd⟩,ma,prod⟩ := pos
  have sent := (map_times r re _ _ _).mp prod
  rw [rigid_mark p r re md,rigid_mark p r re ma.1] at sent
  have mul := p.incidence.projective_times p.moves
  exact PencilMoves.cancel_factor p.incidence.rays nd ((mul _ _ _).mp sent) ((mul _ _ _).mp prod)

theorem rigid_signed (sgn : Continuity.SignedRatio Q e x) : r.send x=x := by
  rcases sgn with hz|pos|⟨_,pos,_,hz,neg⟩
  · exact (p.pin ((r.origin _).mp hz)).trans (p.pin hz).symm
  · exact rigid_positive p r re pos
  have sent := (map_plus r re _ _ _).mp neg
  have fix := (p.pin ((r.origin _).mp hz)).trans (p.pin hz).symm
  rw [rigid_positive p r re pos,fix] at sent
  have add := p.incidence.projective_plus p.moves
  have ops := Seed.moves p.incidence p.moves
  exact ops.cancel hz (ops.commute hz ((add _ _ _).mp sent))
    (ops.commute hz ((add _ _ _).mp neg))

theorem rigid_ball (pt : Flow.Positive Q e t) (ball : Flow.Ball Q e x y t) :
    Flow.Ball Q e (r.send x) (r.send y) t := by
  rcases ball with rfl|⟨_,_,_,_,sub,n,k,sum⟩
  · exact .inl rfl
  have add := (map_plus r re _ _ _).mp sum
  rw [rigid_positive p r re pt] at add
  exact .inr ⟨_,_,_,_,(map_plus r re _ _ _).mp sub,map_norm r re n,map_norm r re k,add⟩

theorem rigid_ratio (s t : X) (rs : Continuity.SignedRatio Q e s)
    (pt : Flow.Positive Q e t) (ball : Flow.Ball Q e s x t) :
    Flow.Ball Q e s (r.send x) t := by
  have sent := rigid_ball p r re pt ball
  rw [rigid_signed p r re rs] at sent
  exact sent
end

/- The polar point is the inverse of the additive opposite. Two
   points of the same axis sharing this polar point must coincide. -/
theorem spine_real_polar (p : Spine Q e f o) (anc : Anchor Q e)
    (ax : Adjoint Q e f x x) (nx : ¬ Origin Q x) :
    ∃ y, Adjoint Q e f y y ∧ Q x y ∧ ∀ z, Radial Q e z → Q z y → z=x := by
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨u,neg⟩ := ops.solve p.origin ax.1 (zero_axis p.origin)
  have nu : ¬ Origin Q u := fun z => nx (((norm_equal p neg).mpr z).symm ▸ p.origin)
  have au := norm_fixed_gap p ax (adjoint_zero p) neg
  obtain ⟨y,ry,_,uy,yu,only⟩ := p.two_sided_inverse au.1 nu
  obtain ⟨_,ay⟩ := adjoint_exists p ry
  have fix := only _ (.inr (au.inverse p ay uy))
  obtain ⟨_,yx⟩ := p.product ry ax.1
  have edge := (ax.at_unit p yx).mpr
    ((anchor_edge p.incidence p.moves anc (product_axis yx)).mpr
      ⟨o,p.origin,ops.commute p.origin (p.left_dist neg yx yu (p.times_zero_right ry))⟩)
  refine ⟨y,fix ▸ ay,edge,?_⟩
  intro z rz hit
  exact ((p.pencil ax.1 nx z).mpr rz).resolve_right (fun no => no ⟨_,edge,hit⟩) |>.symm

theorem real_polar (h : FactorGeometry Q e f o) (_ab : Abelian Q e f)
    (ax : Adjoint Q e f x x) (nx : ¬ Origin Q x) :
    ∃ y, Adjoint Q e f y y ∧ Q x y ∧ ∀ z, Radial Q e z → Q z y → z=x :=
  spine_real_polar h.spine h.anchor ax nx

#print axioms rigid_mark
#print axioms rigid_positive
#print axioms rigid_signed
#print axioms rigid_ball
#print axioms rigid_ratio
#print axioms spine_real_polar
#print axioms real_polar

end Readings
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
