import RelationalNearEntry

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


variable {S T : X → Prop}

local notation "L" => Links K
variable {U V : X → X → Prop}


/-- A matrix restricted to the neighborhood of e and f itself.
    In the reverse direction only horizontal targets must be
    unambiguous in this neighborhood. In the forward direction the
    designated point x must have a horizontal image. -/
def rn_panel (K : X → X → X → Prop) (e f x a b : X) :=
  ∀ y, Links K e y ∨ y=f →
    (∃ p, on_match K e f a b p y ∧
      (Aligned (Links K) e y → ∀ w, Links K e w → on_match K e f a b p w → w=y)) ∧
    ∀ z, Links K e z ∨ z=f →
      ∃ u v, on_match K e f a b y u ∧ on_match K e f a b z v ∧
        on_read K y z u v ∧ (y=x → Aligned (Links K) e u)

/-- There is no test for a transverse contact or a separate
    assertion about points outside the first neighborhood. -/
def rn_pivot (K : X → X → X → Prop) (e f : X) :=
  ∀ x, Links K e x → ∃ a b, rn_panel K e f x a b

theorem rn_strip (p : rn_panel K e f x a b) : rn_matrix K e f a b := by
  intro y hy
  obtain ⟨⟨c,cy,_⟩,q⟩ := p y hy
  refine ⟨⟨c,cy⟩,?_⟩
  intro z hz
  obtain ⟨u,v,yu,zv,read,_⟩ := q z hz
  exact ⟨u,v,yu,zv,read⟩

/-- When a local image of x is on the horizontal axis, its
    comparison with the image of f is either silent or has a
    witnessed hit. The dichotomy comes from horizontal addresses. -/
theorem rn_decide (g : OrbitEquation K e f o) (ho : Origin L o)
    (cov : AxisCover K e o) (et : Links K e t) (pt : Partner K e t)
    (au : Aligned L e u) (read : on_read K x f u v) :
    (∃ z, Partner K f z ∧ Links K x z) ∨
    (∀ M N, LinkedPair K M N → ¬ ProbeHit L M x f) := by
  rcases cov u au with eq|pu
  · subst u
    exact .inr (fun M N m hit => ((read _ _ m).mp hit).elim (fun _ h => ho _ h.2))
  have path : PathEquation K e f o (JointStop K e f o) := g
  rcases lr_touch ho cov et pt (contact_addresses path et v) with ⟨w,pw,vw⟩|vo
  · obtain ⟨M,N,m,uw⟩ := pair_then (pair_back pu) pw
    obtain ⟨j,vj⟩ := m.2.1.2.1 v
    have probe : ProbeHit L (Reverse N) x f :=
      (read _ _ (linked_reverse m.swap)).mpr ⟨j,vj,(m.link uw vj).mpr (links_swap vw)⟩
    obtain ⟨z,fz,xz⟩ := probe
    exact .inl ⟨z,⟨_,_,linked_reverse m.swap,fz⟩,xz⟩
  right
  intro M N m hit
  obtain ⟨z,vz,uz⟩ := (read _ _ m).mp hit
  obtain ⟨w,wu⟩ := m.2.1.2.1 u
  have aw := (m.2.1.2.2 wu e).mpr au
  exact ho w ((total_on_line vo aw).mp ((m.link vz wu).mpr (links_swap uz)))

/-- A silent transverse response at x would make it a second match
    for the single horizontal neighbor. Local exactness rules this out. -/
theorem rn_pivot_tilt (g : OrbitEquation K e f o) (ho : Origin L o)
    (cov : AxisCover K e o) (test : rn_pivot K e f) : rn_tilt K e f := by
  intro x ex
  have pop : Seed.Populated K :=
    ex.elim (fun ⟨_,_,k,_⟩ => ⟨_,_,_,k⟩) (fun ⟨_,_,k,_⟩ => ⟨_,_,_,k⟩)
  have s := g.productive.mp pop
  obtain ⟨t,pt,et⟩ := on_probe g ho cov ex
  obtain ⟨a,b,p⟩ := test x ex
  obtain ⟨u,v,_,_,read,ax⟩ := (p x (.inl ex)).2 f (.inr rfl)
  rcases rn_decide g ho cov et pt (ax rfl) read with hit|quiet
  · exact .inr hit
  obtain ⟨z,zt,unq⟩ := (p t (.inl et)).1
  have eq : x=t := by
    apply unq pt.aligned x ex
    constructor
    · intro M N m
      obtain ⟨j,ej⟩ := m.1.1 e
      have same := total_on_line (rn_lock (pair_self K e) (links_swap et) (links_swap ex))
        (m.1.aligned ej)
      exact (zt.1 M N m).trans ((m.probe_row ej (fun _ => Iff.rfl)).trans
        (same.trans (m.probe_row ej (fun _ => Iff.rfl)).symm))
    intro M N m
    apply (zt.2 M N m).trans
    refine ⟨?_,fun hit => (quiet M N m hit).elim⟩
    rintro ⟨j,fj,tj⟩
    exact (lr_cross_all ho s (m.1.aligned fj) pt (links_swap tj)).elim
  exact .inl (eq.symm ▸ pt.aligned)

#print axioms rn_panel
#print axioms rn_pivot
#print axioms rn_strip
#print axioms rn_decide
#print axioms rn_pivot_tilt
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
