import ReturnBasisWalk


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

/-- A turn preserves the edges. For each paired motion and each
    turned point, one square must close with that same turn. -/
def rb_turn (Q D : X → X → Prop) :=
  (∀ x, ∃ y, D x y) ∧ (∀ y, ∃ x, D x y) ∧
  (∀ {x y u v}, D x u → D y v → (Q x y ↔ Q u v)) ∧
  ∀ M N, sc_pair Q M N → ∀ y v, D y v → ∃ w t, M y w ∧ M v t ∧ D w t

theorem rb_hit (sym : ∀ x y, Q x y → Q y x)
    (m : sc_pair Q M N) (yw : M y w) (x : X) : ProbeHit Q M x y ↔ Q x w := by
  constructor
  · rintro ⟨v,yv,xv⟩
    exact sym _ _ ((sc_row m yv yw x).mp (sym _ _ xv))
  exact fun xw => ⟨w,yw,xw⟩

theorem rb_turn_of (sym : ∀ x y, Q x y → Q y x) (g : rb_turn Q D) : sc_turn Q D := by
  refine ⟨g.1,g.2.1,?_⟩
  intro x y u v xu yv M N m
  obtain ⟨w,t,yw,vt,wt⟩ := g.2.2.2 M N m _ _ yv
  exact (rb_hit sym m yw x).trans ((g.2.2.1 xu wt).trans (rb_hit sym m vt u).symm)

theorem rb_turn_edge (sym : ∀ x y, Q x y → Q y x) (g : sc_turn Q D)
    (xu : D x u) (yv : D y v) : Q x y ↔ Q u v :=
  (rb_hit sym (sc_refl Q) (Eq.refl y) x).symm.trans
    ((g.2.2 xu yv _ _ (sc_refl Q)).trans (rb_hit sym (sc_refl Q) (Eq.refl v) u))

/-- Close a turn under alternate target names. This permits literal
    incidence squares even when two names represent a single row. -/
theorem rb_saturate (sym : ∀ x y, Q x y → Q y x) (g : sc_turn Q D) :
    ∃ T, rb_turn Q T ∧ ∀ x y, D x y → T x y := by
  let T := fun x y => ∃ z, D x z ∧ SameRow Q z y
  have inc : ∀ x y, D x y → T x y := fun _ y h => ⟨y,h,fun _ => Iff.rfl⟩
  refine ⟨T,⟨fun x => (g.1 x).imp (inc x),fun y => (g.2.1 y).imp (fun x => inc x y),?_,?_⟩,inc⟩
  · rintro x y u v ⟨i,xi,iu⟩ ⟨j,yj,jv⟩
    apply (rb_turn_edge sym g xi yj).trans
    exact ⟨fun ij => sym _ _ ((jv u).mp (sym _ _ ((iu j).mp ij))),
      fun uv => sym _ _ ((jv i).mpr (sym _ _ ((iu v).mpr uv)))⟩
  rintro M N m y v ⟨a,ya,av⟩
  obtain ⟨w,yw⟩ := m.1.1 y
  obtain ⟨t,vt⟩ := m.1.1 v
  obtain ⟨b,ab⟩ := m.1.1 a
  obtain ⟨c,wc⟩ := g.1 w
  refine ⟨w,t,yw,vt,c,wc,?_⟩
  intro u
  obtain ⟨x,xu⟩ := g.2.1 u
  obtain ⟨k,ku⟩ := m.2.1.2.1 u
  have left := (rb_turn_edge sym g xu wc).symm.trans
    ((rb_hit sym m yw x).symm.trans ((g.2.2 xu ya _ _ m).trans (rb_hit sym m ab u)))
  have right := (m.2.2 ab ku).symm.trans ((av k).trans (m.2.2 vt ku))
  exact ⟨fun cu => right.mp (sym _ _ (left.mp (sym _ _ cu))),
    fun tu => sym _ _ (left.mpr (sym _ _ (right.mpr tu)))⟩

#print axioms rb_turn
#print axioms rb_hit
#print axioms rb_turn_of
#print axioms rb_turn_edge
#print axioms rb_saturate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
