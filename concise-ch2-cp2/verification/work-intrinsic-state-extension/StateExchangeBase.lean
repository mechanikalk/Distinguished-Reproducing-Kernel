import ClosureEntry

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


local notation "L" => Links K


/-- Independent readings, one slide and a motion of the first axis
    to the quiet direction. The second image is unrestricted. -/
def se_setup (K : X → X → X → Prop) (e i o : X) (D : X → X → Prop) :=
  let Q := Links K
  Origin Q o ∧ (¬ Origin Q e) ∧ AxisCover K e o ∧ RawOrient K e ∧
  Coupled K D ∧ D e i ∧ D o o ∧
  (∀ x, Same Q i o x ↔ Aligned Q e x) ∧
  (∀ x, Same Q e o x ↔ Aligned Q i x) ∧
  (∀ x, ∃ a, Aligned Q e a ∧ Same Q e x a) ∧
  (∃ M, Slide Q i M ∧ M o e)

theorem se_prepare (g : OrbitEquation K e f o) (cov : AxisCover K e o)
    (near : lg_near K e) (many : ∃ a b : X, a≠b) (ex : Links K e x) :
    ∃ i D, Partner K f i ∧ se_setup K e i o D := by
  obtain ⟨ho,rot,_⟩ := cm_axis g cov near many ex
  obtain ⟨D,i,j,c,ei,ij,pi,pj,_⟩ := cm_orbits g cov near many ex
  have ne : ¬ Origin L e := fun z => z x ex
  have pop : Seed.Populated K :=
    ex.elim (fun ⟨_,_,k,_⟩ => ⟨_,_,_,k⟩) (fun ⟨_,_,k,_⟩ => ⟨_,_,_,k⟩)
  have s := g.productive.mp pop
  have path : PathEquation K e f o (JointStop K e f o) := g
  have ad := contact_addresses path ex
  obtain ⟨_,sl,oe⟩ := s.slides
  obtain ⟨b,ob⟩ := c.1 o
  have hb := (c.bridge.origin ob).mp ho
  have bo := (cov b ⟨b,zero_axis hb,fun _ => Iff.rfl⟩).resolve_right (fun p => p.live ne hb)
  have oo : D o o := bo ▸ ob
  have low (z : X) : Same L i o z ↔ Aligned L e z := by
    refine ⟨fun h => cm_horizontal ho cov g s (ad z) ((cm_partner_same pi _ _).mp h),?_⟩
    intro al
    rcases cov z al with eq|pa
    · subst z
      exact ident
    apply (cm_partner_same pi _ _).mpr
    intro a ra
    exact ⟨fun h => (ho a h).elim,fun h => (lr_cross_all ho s ⟨a,ra,fun _ => Iff.rfl⟩ pa
      (links_swap h)).elim⟩
  refine ⟨i,D,pi,ho,ne,cov,rot,c,ei,oo,low,?_,?_,_,⟨sl.toParallel,
    fun h => (cm_partner_same pi _ _).mpr (sl.along h)⟩,oe⟩
  · intro z
    obtain ⟨w,zw⟩ := c.1 z
    obtain ⟨_,_,m,ej⟩ := pj
    exact (bridge_pencil c.bridge ei oo zw).trans ((low w).trans
      ⟨fun a => four_aligned c.bridge.flip ij zw (total_on_axis (linked_reverse m) ej a),
       fun a => total_on_axis m ej (four_aligned c.bridge ij zw a)⟩)
  intro z
  obtain ⟨a,p⟩ := ad z
  exact ⟨a,⟨a,p.1,fun _ => Iff.rfl⟩,lr_read ho cov p⟩

theorem se_vertical (h : se_setup K e i o D) (x : X) :
    ∃ a b, D a b ∧ Aligned L e a ∧ Aligned L i b ∧ Same L i x b := by
  obtain ⟨_,_,_,_,c,ei,_,_,_,ad,_⟩ := h
  obtain ⟨z,zx⟩ := c.2.1 x
  obtain ⟨a,aa,za⟩ := ad z
  obtain ⟨b,ab⟩ := c.1 a
  exact ⟨a,b,ab,aa,four_aligned c.bridge ei ab aa,c.bridge.same ei zx ab za⟩

#print axioms se_setup
#print axioms se_prepare
#print axioms se_vertical
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
