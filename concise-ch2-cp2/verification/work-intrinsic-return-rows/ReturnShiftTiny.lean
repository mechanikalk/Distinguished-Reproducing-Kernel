import ReturnShiftDual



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

/-- The origin, the unit, and the returned diagonal label occur in
    the same unit column and are pairwise distinct. -/
theorem sh_three_column (r : ReturnsAt K e f o) :
    ∃ x t, K x e o ∧ K o e e ∧ K e e t ∧ o≠e ∧ t≠o ∧ t≠e := by
  have g := r.observed
  obtain ⟨_,x,_,_,_,hit⟩ := g.contact
  obtain ⟨h,t,tick,stop,run⟩ := g.path
  obtain ⟨_,_,nz,only⟩ := g.unique_return
  obtain rfl := only t stop
  exact ⟨x,t,(g.zero_label x e).mp hit,g.unit e,
    (g.2.2.2 e e t).mpr ⟨h,t,h,tick,stop,tick,run.diagonal⟩,
    fun eq => r.active (eq ▸ r.spine.origin),
    fun eq => nz (eq.symm ▸ r.spine.origin),fun eq => g.not_initial (eq ▸ stop)⟩

theorem sh_three (w : WholeComparison K) :
    ∃ a b c, LabelUse K a ∧ LabelUse K b ∧ LabelUse K c ∧ a≠b ∧ c≠a ∧ c≠b := by
  obtain ⟨e,f,o,r⟩ := comparison_one.mp w
  obtain ⟨x,t,xo,oe,et,p,q,s⟩ := sh_three_column r
  exact ⟨o,e,t,⟨x,e,xo⟩,⟨o,e,oe⟩,⟨e,e,et⟩,p,q,s⟩

theorem sh_not_tiny (g : ∀ x y z, K x y z → z=o ∨ z=e) : ¬ WholeComparison K := by
  intro w
  obtain ⟨a,b,c,⟨_,_,ha⟩,⟨_,_,hb⟩,⟨_,_,hc⟩,ab,ca,cb⟩ := sh_three w
  rcases g _ _ c hc with co|ce
  · have ae := (g _ _ a ha).resolve_left (fun h => ca (co.trans h.symm))
    have be := (g _ _ b hb).resolve_left (fun h => cb (co.trans h.symm))
    exact ab (ae.trans be.symm)
  have ao := (g _ _ a ha).resolve_right (fun h => ca (ce.trans h.symm))
  have bo := (g _ _ b hb).resolve_right (fun h => cb (ce.trans h.symm))
  exact ab (ao.trans bo.symm)

#print axioms sh_three_column
#print axioms sh_three
#print axioms sh_not_tiny
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
