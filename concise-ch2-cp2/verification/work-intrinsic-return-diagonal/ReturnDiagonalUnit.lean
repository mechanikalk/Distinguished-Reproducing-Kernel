import ReturnLanguageSolution
import ReturnLanguageGap


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}

/-- Every incident pair measures the same unit in compact quadrance. -/
theorem dg_incident (p : Spine Q e f o) (anc : Anchor Q e) (edge : Q x y) (z : X) :
    Projective.quadrance Q e true x y z ↔ z=e := by
  have op := Seed.moves p.incidence p.moves
  have mul := p.incidence.projective_times p.moves
  have add := p.incidence.projective_plus p.moves
  obtain ⟨q,t,met,only⟩ := metric_value p anc x y
  have qe : q=e := by
    obtain ⟨_,_,_,_,a,⟨_,pair,step⟩,_,_,c,prod,div,sub⟩ := met
    obtain ⟨_,zero,back⟩ := (anchor_edge p.incidence p.moves anc pair.1).mp
      ((pair_hit p pair).mp edge)
    obtain rfl := p.pin zero
    obtain rfl := op.single p.origin ((add _ _ _).mp step) back
    have ac := (mul _ _ _).mp prod
    obtain rfl := p.incidence.rays.single ac (p.times_zero_left (product_axes ac).2)
    have ct := (mul _ _ _).mp div
    obtain rfl := p.incidence.rays.single ct (p.times_zero_left (product_axes ct).2)
    have oq := (add _ _ _).mp sub
    exact op.single p.origin (op.plus_zero ((add _ _ _).mpr oq).2.1 p.origin)
      (op.commute p.origin oq)
  exact ⟨fun ⟨_,m⟩ => ((only _ _ m).1).trans qe,fun hz => (hz.trans qe.symm).symm ▸
    (show Projective.quadrance Q e true x y q from ⟨t,met⟩)⟩

/-- Every diagonal spread is another reading of that same unit. -/
theorem dg_diagonal (p : Spine Q e f o) (anc : Anchor Q e) (x z : X) :
    Projective.spread Q e true x x z ↔ z=e := by
  obtain ⟨q,t,met,only⟩ := metric_value p anc x x
  have te : t=e := by
    obtain ⟨_,⟨_,l,_,r,den⟩,_,inv,a,form,_,star,_,prod,div,_⟩ := met
    obtain ⟨_,_,_,uniq⟩ := form_value p true x x
    obtain rfl := (uniq _ l).trans (uniq a form).symm
    obtain rfl := (uniq _ r).trans (uniq _ form).symm
    obtain ⟨_,pair,step⟩ := form
    have add := (p.incidence.projective_plus p.moves _ _ _).mp step
    have fa := (adjoint_unit p).add p (norm_square_fixed p (diagonal_square p anc pair)) add add
    have fb := (conjugate_iff p anc).mp ((projective_star_iff p).mp star)
    obtain rfl := adjoint_unique p fb fa
    have mul := p.incidence.projective_times p.moves
    obtain rfl := p.incidence.rays.single ((mul _ _ _).mp prod) ((mul _ _ _).mp den)
    exact p.incidence.rays.single ((mul _ _ _).mp div) ((mul _ _ _).mp inv)
  exact ⟨fun ⟨_,m⟩ => ((only _ _ m).2).trans te,fun hz => (hz.trans te.symm).symm ▸
    (show Projective.spread Q e true x x t from ⟨q,met⟩)⟩

#print axioms dg_incident
#print axioms dg_diagonal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
