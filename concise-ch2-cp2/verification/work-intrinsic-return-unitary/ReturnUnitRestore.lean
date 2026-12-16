import ReturnUnitProcess

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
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
variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}

/-- Even two different paired actions, neither necessarily simultaneous,
now agree in both product orders at every input, up to repeated names. -/
theorem uc_pairs (g : uc_process Q e o G) (d : sc_pair Q D T) (p : sc_pair Q H J)
    (a : Chain H D x y) (b : Chain D H x z) : SameRow Q y z := by
  obtain ⟨Y,R,F,E,I,O,b',sep,_,de,dz,s,anc⟩ := uc_plane g.1
  have ab : Abelian R E I := fun h => uc_scalar g b' de dz sep s anc h
  obtain ⟨u,xu,uy⟩ := a
  obtain ⟨v,xv,vz⟩ := b
  exact uc_pull g.1 b' de dz sep s ab d p xv xu uy vz

/-- Pick one trajectory, layer and isolating column for a target.
The same witnesses work for every simultaneous action and for the
original tester A. No global choice of trajectories is required. -/
theorem uc_uniform (g : uc_process Q e o G) (trial : co_trials Q e o A)
    (ra : Radial Q e a) :
    a=o ∨ ∃ H J S k, sc_pair Q H J ∧ ge_walk Q e H S a ∧ S a ∧ Q a k ∧
      (∀ z, S z → Q z k → z=a) ∧ co_overlap Q A H ∧
      ∀ D, sc_pair Q D D → co_overlap Q D H := by
  rcases trial a ra with eq|⟨H,J,S,k,h,w,sa,ak,pin,overlap⟩
  · exact .inl eq
  refine .inr ⟨H,J,S,k,h,w,sa,ak,pin,overlap,?_⟩
  intro D d
  have br : Bridge Q Q D := ⟨d.1.1,d.1.2.1,fun a b => d.2.2 a b⟩
  have nat : rs_natural Q D H := by
    intro x y u v t xu xy yt uv
    exact uc_pairs g d h (x:=x) ⟨y,xy,yt⟩ ⟨u,xu,uv⟩
  exact co_of_natural br h nat ak

/-- Restore the trials for any simultaneous action using the transverse
motion as the only source of trajectories. -/
theorem uc_trials (g : uc_process Q e o G) (d : sc_pair Q D D) :
    co_trials Q e o D := by
  obtain ⟨_,_,_,_,_,trial⟩ := g.1.2.2.2.2
  intro a ra
  rcases uc_uniform g trial ra with eq|⟨H,J,S,k,h,w,sa,ak,pin,_,all⟩
  · exact .inl eq
  exact .inr ⟨H,J,S,k,h,w,sa,ak,pin,all D d⟩

/-- Keep both marks and the actual displacement fixed. -/
theorem uc_equivalent : uc_process Q e o G ↔ mt_process Q e o G := by
  constructor
  · exact fun g => ⟨g.1.1,g.1.2.1,g.1.2.2.1,g.1.2.2.2,fun _ d => uc_trials g d⟩
  intro t
  have g : uc_base Q e o G := ⟨t.1,t.2.1,t.2.2.1,t.2.2.2.1⟩
  refine ⟨g,?_⟩
  intro D H d h
  have br : Bridge Q Q D := ⟨d.1.1,d.1.2.1,fun a b => d.2.2 a b⟩
  have trial := t.2.2.2.2 D d
  obtain ⟨_,_,_,_,ek,_⟩ := co_ref trial (mt_ne g.2.1 (g.2.2.1 e (.inl rfl)))
  exact co_of_natural br h (mt_every (uc_stage g) br trial h) ek

/-- A single shared comparison on the two composite paths is equivalent
to one edge surviving opposite orders. No chart is needed. -/
theorem uc_edges : uc_process Q e o G ↔ uc_base Q e o G ∧ rs_test Q := by
  apply and_congr Iff.rfl
  constructor
  · intro h M D m d
    exact co_cancel ⟨d.1.1,d.1.2.1,fun a b => d.2.2 a b⟩ m (h D M d m)
  intro h D M d m
  exact co_expand ⟨d.1.1,d.1.2.1,fun a b => d.2.2 a b⟩ m (h M D m d)

/-- On any separated chart provided by the base, product commutation
is exactly the remaining test. -/
theorem uc_chart_iff (g : uc_base Q e o G) (d : Bridge Q R F)
    (de : F e E) (dz : F o O) (sep : ∀ a b, SameRow R a b → a=b)
    (p : Spine R E I O) (anc : Anchor R E) :
    rs_test Q ↔ Abelian R E I := by
  constructor
  · intro test x y z h
    exact uc_scalar (uc_edges.mpr ⟨g,test⟩) d de dz sep p anc h
  intro ab
  intro M D m a
  have b : Bridge Q Q D := ⟨a.1.1,a.1.2.1,fun x y => a.2.2 x y⟩
  obtain ⟨_,_,_,_,_,trial⟩ := g.2.2.2.2
  obtain ⟨_,_,_,_,ek,_⟩ := co_ref trial (mt_ne g.2.1 (g.2.2.1 e (.inl rfl)))
  exact co_cancel b m (co_of_natural b m (uc_pull g d de dz sep p ab a m) ek)

/-- Before the final check one already has a chart with all the scalar
roots. On it the last check is equivalent to skew commutation alone. -/
theorem uc_skew_iff (g : uc_base Q e o G) (d : Bridge Q R F)
    (de : F e E) (dz : F o O) (sep : ∀ a b, SameRow R a b → a=b)
    (p : Spine R E I O) (anc : Anchor R E) :
    rs_test Q ↔ ∀ {x a y b}, Adjoint R E I x a → Plus R E I x a O →
      Adjoint R E I y b → Plus R E I y b O → CommutesAt R E I x y := by
  constructor
  · intro test x a y b h z k w
    obtain ⟨_,xy⟩ := p.product h.radial k.radial
    exact ⟨_,xy,(uc_chart_iff g d de dz sep p anc).mp test xy⟩
  intro sk
  apply (uc_chart_iff g d de dz sep p anc).mpr
  exact uc_abelian p (uc_mixed p (fun _ xx => uc_roots g d de dz sep p xx.1) sk) sk

#print axioms uc_pairs
#print axioms uc_uniform
#print axioms uc_trials
#print axioms uc_equivalent
#print axioms uc_edges
#print axioms uc_chart_iff
#print axioms uc_skew_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
