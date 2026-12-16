import ReturnFrameSign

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

/-- On a self-incident reference the original displacement interchanges
the two marks. Its square consequently fixes every row. -/
theorem cf_reflect (g : cf_seed Q e o M) (loop : Q e e) :
    M e o ∧ ∀ x y z, M x y → M y z → SameRow Q x z := by
  obtain ⟨a,ea⟩ := (cf_neg_parallel g).1.total e
  obtain ⟨w,ew⟩ := g.2.1.1.total e
  have row := cf_loop_step g loop (x:=a) ⟨e,cf_neg_symm g ea,ew⟩ ea
  have wo := (cf_empty g).2 w |>.mp (fun t wt => (cf_empty g).1 t ((row t).mp wt))
  subst w
  have oe := g.2.1.2.1
  exact ⟨ew,fun _ y _ xy yz => cf_centred g (chain_parallel g.2.1.1 g.2.1.1)
    ⟨e,oe,ew⟩ (ex_live_e g.1 g.2.1) ⟨o,ew,oe⟩ (fun _ => Iff.rfl) ⟨y,xy,yz⟩⟩

/-- Translation by e does not affect the projection in the quiet
direction f. -/
theorem cf_project (g : cf_seed Q e o M) (nf : ¬ Origin Q f)
    (q : sx_quiet Q e f) (sum : IntrinsicSum Q e x y) : Same Q f x y := by
  have law := cf_addition g
  have quiet := cf_reverse g nf q
  have zero : Same Q f o e :=
    fun t rt => ⟨fun a => (law.origin t a).elim,fun a => (quiet t rt a).elim⟩
  exact law.reversible.compatible nf zero ident (law.reversible.zero law.origin x).1 sum

/-- Remove the translated origin from each output. A common probe at
f and its second image makes the square of this centred motion fix f.
It therefore fixes all rows. -/
theorem cf_twice (g : cf_seed Q e o M) (q : sx_quiet Q e f)
    (fu : M f u) (uv : M u v) (rt : Radial Q f t) (ft : Q f t) (vt : Q v t) :
    Q e e ∨ Q u t := by
  let C := fun x z => ∃ y, M x y ∧ IntrinsicSum Q e z y
  obtain ⟨p,oe,_⟩ := cf_translate g (ex_live_e g.1 g.2.1)
  have m := g.2.1.1
  have c : Generation.Parallel Q C := parallel_join m p
  have oo : C o o := ⟨e,g.2.1.2.1,oe⟩
  have nf : ¬ Origin Q f := fun h => h _ ft
  obtain ⟨a,au⟩ := p.onto u
  have fa : C f a := ⟨u,fu,au⟩
  obtain ⟨b,ab⟩ := c.total a
  obtain ⟨w,aw,bw⟩ := id ab
  have same := (m.compare nf aw uv).mp (cf_project g nf q au)
  have bt := (cf_project g nf q bw t rt).mpr ((same t rt).mpr vt)
  have sq := chain_parallel c c
  have zero : Chain C C o o := ⟨o,oo,oo⟩
  have fb : Chain C C f b := ⟨a,fa,w,aw,bw⟩
  have fix := ge_touch (cf_aligned g sq zero fb) ft bt
  obtain ⟨_,d⟩ := cf_rigid_pair g c oo
  rcases cf_sign g d (fun _ y _ xy yz =>
      cf_centred g sq zero nf fb fix ⟨y,xy,yz⟩) with pos|neg
  · exact .inr ((cf_project g nf q au t rt).mp ((pos fa t).mp ft))
  obtain ⟨i,ei⟩ := m.total e
  obtain ⟨j,ji⟩ := p.onto i
  have inv : IntrinsicSum Q e j o := neg ⟨i,ei,ji⟩
  have row := (cf_addition g).single ji inv
  exact .inl ((g.2.1.2.2 _ _ ei).resolve_right
    (fun ⟨k,_,ik⟩ => (cf_empty g).1 _ ((row _).mp ik)))

/-- One and the same positive test covers both orientations. -/
theorem cf_period (g : cf_seed Q e o M) (turns : co_turns Q e o)
    (q : sx_quiet Q e f) (d : Bridge Q Q D) (fe : D f e) :
    (∃ u v t, M f u ∧ M u v ∧ Radial Q f t ∧ Q f t ∧ Q v t) ↔
    (Q e e ∨ ∀ x, Radial Q e x → ¬ M x x) := by
  have live := ex_live_e g.1 g.2.1
  have zero := (cf_empty g).1
  have ne : e≠o := fun eq => live (eq.symm ▸ zero)
  have localTest := cf_local g.1 g.2.1 turns ne q d fe
  constructor
  · rintro ⟨u,v,t,fu,uv,rt,ft,vt⟩
    exact (cf_twice g q fu uv rt ft vt).imp id (fun ut => localTest.mpr ⟨u,t,fu,rt,ft,ut⟩)
  have nf : ¬ Origin Q f := fun h => live ((d.origin fe).mp h)
  obtain ⟨a,ra,ea⟩ := (ex_decide g.1 g.2.1 g.2.2.1.1 e).resolve_right
    (fun s => zero e (((ex_contact_of g.1 g.2.1 q).2 _ _ g.2.1.2.1).mpr s))
  obtain ⟨t,ta,_,rt⟩ := d.flip.ray fe ra
  have ft := (d.edge fe ta).mpr ea
  obtain ⟨u,fu⟩ := g.2.1.1.total f
  obtain ⟨v,uv⟩ := g.2.1.1.total u
  intro h
  refine ⟨u,v,t,fu,uv,rt,ft,?_⟩
  rcases h with loop|free
  · exact ((cf_reflect g loop).2 f u v fu uv t).mp ft
  have base : uc_base Q e o M := ⟨g.1,g.2.1,free,turns⟩
  have sl := gr_turn_slides g.1 zero (uc_step base) turns.1
    (co_axes (uc_stage base)) g.2.2.1.1 nf q
  exact (sl.along uv t rt).mp ((sl.along fu t rt).mp ft)

#print axioms cf_reflect
#print axioms cf_project
#print axioms cf_twice
#print axioms cf_period
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
