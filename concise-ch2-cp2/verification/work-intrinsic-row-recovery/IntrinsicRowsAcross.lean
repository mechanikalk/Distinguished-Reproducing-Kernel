import SymmetryCoreEntry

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
variable {Y : Type} {R : Y → Y → Prop} {D : X → Y → Prop}
variable {M N : X → X → Prop}
variable {a b c d : Y}

/-- A motion on names descends by using all representatives at each end. -/
def ir_push (D : X → Y → Prop) (M : X → X → Prop) (a b : Y) :=
  ∃ x y, D x a ∧ D y b ∧ M x y

theorem ir_total (g : Bridge Q R D) (m : ∀ x, ∃ y, M x y) (a : Y) :
    ∃ b, ir_push D M a b := by
  obtain ⟨x,xa⟩ := g.right a
  obtain ⟨y,xy⟩ := m x
  obtain ⟨b,yb⟩ := g.left y
  exact ⟨b,x,y,xa,yb,xy⟩

theorem ir_onto (g : Bridge Q R D) (m : ∀ y, ∃ x, M x y) (b : Y) :
    ∃ a, ir_push D M a b := by
  obtain ⟨y,yb⟩ := g.right b
  obtain ⟨x,xy⟩ := m y
  obtain ⟨a,xa⟩ := g.left x
  exact ⟨a,x,y,xa,yb,xy⟩

theorem ir_push_sym (g : Bridge Q R D) (sy : ∀ x y, Q x y → Q y x) :
    ∀ a b, R a b → R b a := by
  intro a b h
  obtain ⟨x,xa⟩ := g.right a
  obtain ⟨y,yb⟩ := g.right b
  exact (g.edge yb xa).mp (sy x y ((g.edge xa yb).mpr h))

theorem ir_same (g : Bridge Q R D) (kc : D k c) (xa : D x a) (yb : D y b) :
    Same Q k x y ↔ Same R c a b :=
  ⟨g.same kc xa yb,g.flip.same kc xa yb⟩

theorem ir_push_row (g : Bridge Q R D) (xa : D x a) (yb : D y b) :
    SameRow Q x y ↔ SameRow R a b := by
  constructor
  · intro row c
    obtain ⟨k,kc⟩ := g.right c
    exact (g.edge xa kc).symm.trans ((row k).trans (g.edge yb kc))
  intro row k
  obtain ⟨c,kc⟩ := g.left k
  exact (g.edge xa kc).trans ((row c).trans (g.edge yb kc).symm)

theorem ir_aligned (g : Bridge Q R D) (xa : D x a) (yb : D y b) :
    Aligned Q x y ↔ Aligned R a b := by
  constructor
  · rintro ⟨k,r,row⟩
    obtain ⟨c,kc,_,r'⟩ := g.ray xa r
    exact ⟨c,r',(ir_push_row g kc yb).mp row⟩
  rintro ⟨c,r,row⟩
  obtain ⟨k,kc,_,r'⟩ := g.flip.ray xa r
  exact ⟨k,r',(ir_push_row g kc yb).mpr row⟩

theorem ir_parallel (g : Bridge Q R D) (m : Generation.Parallel Q M) :
    Generation.Parallel R (ir_push D M) := by
  refine ⟨ir_total g m.total,ir_onto g m.onto,?_⟩
  rintro t a b c d nt ⟨x,u,xa,uc,p⟩ ⟨y,v,yb,vd,q⟩
  obtain ⟨k,kt⟩ := g.right t
  have nk : ¬ Origin Q k := fun z => nt ((g.origin kt).mp z)
  exact (ir_same g kt xa yb).symm.trans ((m.compare nk p q).trans (ir_same g kt uc vd))

theorem ir_line (g : Bridge Q R D) (m : LineMotion Q M) : LineMotion R (ir_push D M) := by
  refine ⟨ir_total g m.1,ir_onto g m.2.1,?_⟩
  rintro a b ⟨x,y,xa,yb,p⟩ c
  obtain ⟨k,kc⟩ := g.right c
  exact (ir_aligned g kc xa).symm.trans ((m.2.2 p k).trans (ir_aligned g kc yb))

theorem ir_pair (g : Bridge Q R D) (m : sc_pair Q M N) :
    sc_pair R (ir_push D M) (ir_push D N) := by
  refine ⟨ir_line g m.1,ir_line g m.2.1,?_⟩
  rintro a b c d ⟨x,u,xa,uc,p⟩ ⟨y,v,yb,vd,q⟩
  exact (g.edge xa yb).symm.trans ((m.2.2 p q).trans (g.edge uc vd))

/-- If the second input has aliases, a pushed probe may start at any of
    them. The second motion of the pair and symmetry of the graph make
    the answer independent of that choice. -/
theorem ir_hit (g : Bridge Q R D) (sy : ∀ x y, Q x y → Q y x)
    (m : sc_pair Q M N) (xa : D x a) (yb : D y b) :
    ProbeHit Q M x y ↔ ProbeHit R (ir_push D M) a b := by
  constructor
  · rintro ⟨z,yz,h⟩
    obtain ⟨c,zc⟩ := g.left z
    exact ⟨c,⟨y,z,yb,zc,yz⟩,(g.edge xa zc).mp h⟩
  rintro ⟨c,⟨u,v,ub,vc,uv⟩,h⟩
  obtain ⟨w,yw⟩ := m.1.1 y
  obtain ⟨z,zx⟩ := m.2.1.2.1 x
  have uz := (m.2.2 uv zx).mpr (sy _ _ ((g.edge xa vc).mpr h))
  have yz := (g.flip.same_row ub yb z).mp uz
  exact ⟨w,yw,sy _ _ ((m.2.2 yw zx).mp yz)⟩

theorem ir_turn (g : Bridge Q R D) (sy : ∀ x y, Q x y → Q y x) (t : sc_turn Q M) :
    sc_turn R (ir_push D M) := by
  refine ⟨ir_total g t.1,ir_onto g t.2.1,?_⟩
  rintro a b c d ⟨x,u,xa,uc,p⟩ ⟨y,v,yb,vd,q⟩ U V m
  have s := ir_push_sym g sy
  exact (ir_hit g.flip s m xa yb).trans
    ((t.2.2 p q _ _ (ir_pair g.flip m)).trans (ir_hit g.flip s m uc vd).symm)

theorem ir_orientation (g : Bridge Q R D) (sy : ∀ x y, Q x y → Q y x)
    (ea : D e a) (turn : ∀ x, ∃ y T, sc_turn Q T ∧ T x y ∧ Aligned Q e y) :
    ∀ b, ∃ c U, sc_turn R U ∧ U b c ∧ Aligned R a c := by
  intro b
  obtain ⟨x,xb⟩ := g.right b
  obtain ⟨y,T,m,xy,h⟩ := turn x
  obtain ⟨c,yc⟩ := g.left y
  exact ⟨c,_,ir_turn g sy m,⟨x,y,xb,yc,xy⟩,(ir_aligned g ea yc).mp h⟩

#print axioms ir_push
#print axioms ir_total
#print axioms ir_onto
#print axioms ir_push_sym
#print axioms ir_same
#print axioms ir_push_row
#print axioms ir_aligned
#print axioms ir_parallel
#print axioms ir_line
#print axioms ir_pair
#print axioms ir_hit
#print axioms ir_turn
#print axioms ir_orientation
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

