import RayTranspose

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RayCycle
open Seed Direction Generation Continuity AreaLaw
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Radial Plus Times Grid Origin)
open MotionTest Fibres ContactsTest Readings Probes

variable {X : Type} {K : X → X → X → Prop} {e f o : X}


open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open PencilMoves (product_axis zero_axis)
variable {Q : X → X → Prop} {a b c d i j k t u v w x y z : X}
variable {D M N : X → X → Prop}

open NativeIncidencePlane (Same)
open Release
variable {r₁ r₂ q s : X}


/-- The two lists of compact zeros on the marked axes determine
    a row. A matching pair of probes is (a,0) and (0,a). -/
theorem axes_determine (r : ReturnsAt K e f o)
    (test : ∀ a b, Grid (Links K) e f o a b →
      (K u a o ↔ K v a o) ∧ (K u b o ↔ K v b o)) : SameRow (Links K) u v := by
  have p := r.spine
  apply p.separate
  · intro a ha
    obtain ⟨b,g⟩ := p.incidence.make p.moves (zero_axis p.origin) ha
    exact (compact_link r).symm.trans (((test a b g).1).trans (compact_link r))
  intro b hb
  obtain ⟨i,a,g⟩ := p.cover b
  have ob := (p.vertical b).mpr ⟨b,hb,fun _ => Iff.rfl⟩
  obtain rfl := p.silent g.1 (link ob (flip g.2.2.1))
  exact (compact_link r).symm.trans (((test a b g).2).trans (compact_link r))

/-- Apply the same pair of probes to both adjoints. The first comparison
    switches sign for the turn. The second stays compact. -/
theorem paired_axes (r : ReturnsAt K e f o)
    (sw : Cycle.Exchange (Links K) e f x u) (turn : Cycle.Plane (Links K) e f o x v)
    (g : Grid (Links K) e f o a b) :
    (∀ d, (K u a d ↔ K x b d) ∧ (K u b d ↔ K x a d) ∧ (K v b d ↔ K x a d)) ∧
    (K v a o ↔ Dual (Links K) e false x b o) := by
  have p := r.spine
  have ga := p.row_zero g.2.1
  have s : Cycle.Exchange (Links K) e f a b := ⟨a,o,ga,g⟩
  have t : Cycle.Plane (Links K) e f o a b :=
    ⟨a,o,o,ga,(Seed.moves p.incidence p.moves).plus_zero (zero_axis p.origin) p.origin,g⟩
  exact ⟨fun d => ⟨exchange_table r (exchange_reverse sw) s d,
    exchange_table r (exchange_reverse sw) (exchange_reverse s) d,(plane_kernel r turn t d).symm⟩,
    transpose_pole r turn t⟩

/-- The self-adjoint exchange is recovered by swapping compact
    zero observations on corresponding axis probes. -/
theorem self_axes (r : ReturnsAt K e f o) :
    Cycle.Exchange (Links K) e f x u ↔
      ∀ a b, Grid (Links K) e f o a b →
        (K u a o ↔ K x b o) ∧ (K u b o ↔ K x a o) := by
  have p := r.spine
  obtain ⟨v,t⟩ := plane_total p x
  have run {y} (s : Cycle.Exchange (Links K) e f x y) {a b}
      (g : Grid (Links K) e f o a b) := (paired_axes r s t g).1 o
  constructor
  · exact fun s _ _ g => ⟨(run s g).1,(run s g).2.1⟩
  intro h
  obtain ⟨y,s⟩ := exchange_total p x
  have row : SameRow (Links K) u y := axes_determine r fun a b g =>
    ⟨(h a b g).1.trans (run s g).1.symm,(h a b g).2.trans (run s g).2.1.symm⟩
  obtain ⟨a,b,gx,gy⟩ := s
  obtain ⟨_,_,gu⟩ := p.cover u
  obtain ⟨rfl,rfl⟩ := p.incidence.coords p.moves gu gy row
  exact ⟨_,_,gx,gu⟩

/-- Replacing just the first list by poles of the negative table
    recovers the skew-adjoint quarter-turn on all rows. -/
theorem skew_axes (r : ReturnsAt K e f o) :
    Cycle.Plane (Links K) e f o x v ↔
      ∀ a b, Grid (Links K) e f o a b →
        (K v a o ↔ Dual (Links K) e false x b o) ∧ (K v b o ↔ K x a o) := by
  have p := r.spine
  obtain ⟨u,s⟩ := exchange_total p x
  have run {y} (t : Cycle.Plane (Links K) e f o x y) {a b}
      (g : Grid (Links K) e f o a b) := paired_axes r s t g
  constructor
  · exact fun t _ _ g => ⟨(run t g).2,((run t g).1 o).2.2⟩
  intro h
  obtain ⟨y,t⟩ := plane_total p x
  have row : SameRow (Links K) v y := axes_determine r fun a b g =>
    ⟨(h a b g).1.trans (run t g).2.symm,(h a b g).2.trans ((run t g).1 o).2.2.symm⟩
  obtain ⟨a,b,c,gx,neg,gy⟩ := t
  obtain ⟨_,_,gv⟩ := p.cover v
  obtain ⟨rfl,rfl⟩ := p.incidence.coords p.moves gv gy row
  exact ⟨_,_,_,gx,neg,gv⟩

#print axioms axes_determine
#print axioms paired_axes
#print axioms self_axes
#print axioms skew_axes
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RayCycle
