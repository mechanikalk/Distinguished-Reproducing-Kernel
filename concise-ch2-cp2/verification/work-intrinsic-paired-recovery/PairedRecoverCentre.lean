import PairedRecoverPivot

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
open NativeIncidencePlane (Power)

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}

/-- Reading the same right argument on the marked axis multiplies
    by a fixed factor on the right. This works before commutation. -/
theorem pr_column (p : Spine Q e f o) (ev : Projective.pairing Q e e v k)
    (xy : Times Q e f x k y) : Projective.pairing Q e x v y := by
  have rx := (product_axes xy).1
  rcases p.split rx with zero|live
  · obtain rfl := p.pin zero
    obtain rfl := p.incidence.rays.single xy (p.times_zero_left ev.1)
    exact origin_pair p v
  obtain ⟨_,par,oo,ex⟩ := p.normalize rx live
  exact Paired.pair_left p par oo ex ex ev xy

/-- An origin-fixing parallel move carrying all probes of one
    column to a common second column acts by a central multiplier.
    If the multiplier is a, the new column reads k with ak=1.
    On the whole axis (ax)k=x=(xa)k. -/
theorem pr_central (p : Spine Q e f o) (par : Generation.Parallel Q M)
    (oo : M o o) (ea : M e a) (read : ∀ {x y}, M x y → SameProbes Q x e y v) :
    ScalarCentre Q e f a := by
  obtain ⟨k,rk,ev,_⟩ := pair_value p e v
  have ra := p.parallel_axis par oo (.inl rfl) ea
  have back {x y} (rx : Radial Q e x) (xy : M x y) : Times Q e f y k x := by
    obtain ⟨_,yk⟩ := p.product (p.parallel_axis par oo rx xy) rk
    have eq := pair_unique p (pr_column p ev yk)
      ((probe_pair p (read xy) _).mp (p.unit_pair rx))
    exact eq ▸ yk
  have ak := back (.inl rfl) ea
  have nk : ¬ Origin Q k := by
    intro zero
    obtain rfl := p.pin zero
    exact p.unit (p.incidence.rays.single ak (p.times_zero_right ra) ▸ p.origin)
  intro x y ax
  have rx := (product_axes ax).2
  obtain ⟨w,xa⟩ := p.product rx ra
  have wy := p.cancel_right nk (p.associate xa ak (p.unit_right rx))
    (back rx (p.parallel_at par oo ea ax))
  exact wy ▸ xa

theorem pr_axis_center (p : Spine Q e f o) (test : pr_repeat Q e)
    (ra : Radial Q e a) (na : ¬ Origin Q a) :
    ScalarCentre Q e f a ∧ ∃ z, Times Q e f z z a := by
  obtain ⟨z,M,N,m,n,read,ez,za⟩ := test _ ra na
  have g := pr_parallel p.symmetric m n read
  have oo := pr_fixes p.origin (fun r s => p.axis r s) m n read
  have rz := p.parallel_axis g oo (.inl rfl) ez
  refine ⟨?_,z,p.parallel_product g oo ez rz za⟩
  obtain ⟨i,ei⟩ := n.1 e
  obtain ⟨v,iv⟩ := n.1 i
  apply pr_central (v:=v) p (parallel_join g (parallel_reverse g)) ⟨o,oo,oo⟩ ⟨z,ez,za⟩
  rintro _ _ ⟨_,xu,uy⟩ D d
  exact (read xu ei D d).trans (read uy iv D d)

/-- The same repetition supplies commutativity and roots of every
    scalar. No commutation or root property is in the input. -/
theorem pr_arithmetic (p : Spine Q e f o) (test : pr_repeat Q e) :
    Abelian Q e f ∧ ∀ a, Radial Q e a → ∃ z, Times Q e f z z a := by
  constructor
  · intro a b d ab
    obtain ⟨ra,rb⟩ := product_axes ab
    rcases p.split ra with zero|na
    · obtain rfl := p.pin zero
      obtain rfl := p.incidence.rays.single ab (p.times_zero_left rb)
      exact p.times_zero_right rb
    exact (pr_axis_center p test ra na).1 ab
  intro a ra
  rcases p.split ra with zero|na
  · obtain rfl := p.pin zero
    exact ⟨_,p.times_zero_left ra⟩
  exact (pr_axis_center p test ra na).2

theorem pr_commute (p : Spine Q e f o) (test : pr_repeat Q e) : Commute Q :=
  (commute_abelian p).mpr (pr_arithmetic p test).1

#print axioms pr_column
#print axioms pr_central
#print axioms pr_axis_center
#print axioms pr_arithmetic
#print axioms pr_commute
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
