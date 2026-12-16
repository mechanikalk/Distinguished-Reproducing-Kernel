import ReturnExcTruth
import ReturnExcCompare
import ReturnExcArithmetic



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


variable {Y : Type} {R : Y → Y → Prop} {G : X → Y → Prop} {E O : Y}

variable {N' : Y → Y → Prop} {u' v' w' : Y}

/-- Either projective truth table alone identifies the unit among
    incidence correspondences. No labels are supplied for true or false. -/
theorem ex_gates (g : ex_joint Q e o M) (h : ex_joint R E O N') (d : Bridge Q R G) :
    (G e E ↔ ir_carry G (Projective.both Q e) (Projective.both R E)) ∧
    (G e E ↔ ir_carry G (Projective.either Q e) (Projective.either R E)) := by
  obtain ⟨v,ev⟩ := d.left e
  have bit := (ex_truth g e e).1.mpr (.inr rfl)
  have back (p : Projective.bit R E v) : G e E :=
    (ex_shared_bit g h d).mpr ⟨e,v,ev,ex_live_e g.1 (ex_shift_of g.2.1),bit,p⟩
  have ops := (ex_operations g h d).2
  refine ⟨⟨fun a => (ops.mp a).2.2.2.2.1,fun c =>
    back (((c ev ev ev).mp ⟨bit,bit,bit⟩).1)⟩,⟨fun a => (ops.mp a).2.2.2.2.2.1,?_⟩⟩
  intro c
  obtain ⟨t,et⟩ := g.2.1.1.total e
  have plus := (ex_successor g (.inl rfl)).mp et
  exact back (((c ev ev ev).mp ⟨bit,bit,t,e,plus,bit,plus⟩).1)

/-- The same unit correspondence can be read from one displacement,
    either whole signed table, a common diagonal spread, multiplication
    or either truth table. It carries all the recovered operations. -/
theorem ex_tests (g : ex_joint Q e o M) (h : ex_joint R E O N')
    (d : Bridge Q R G) (xu : G x u') (yw : G y w') (xy : M x y) (uv : N' u' v') :
    let P := SameRow R w' v'
    (P ↔ G e E) ∧
    (∀ sign, P ↔ ir_carry G (Dual Q e sign) (Dual R E sign)) ∧
    (∀ a b, P ↔ ∃ i j, G i j ∧ Projective.spread Q e true a a i ∧
      Projective.spread R E true b b j) ∧
    (P ↔ ir_carry G (Projective.times Q e) (Projective.times R E)) ∧
    (P ↔ ir_carry G (Projective.both Q e) (Projective.both R E)) ∧
    (P ↔ ir_carry G (Projective.either Q e) (Projective.either R E)) ∧
    (P ↔ ir_carry_ops G Q R e E) ∧
    (P → ∀ sign,
      ir_carry G (Projective.quadrance Q e sign) (Projective.quadrance R E sign) ∧
      ir_carry G (Projective.spread Q e sign) (Projective.spread R E sign)) := by
  obtain ⟨eq,both⟩ := ex_compare g h d xu yw xy uv
  obtain ⟨times,ops⟩ := ex_operations g h d
  obtain ⟨land,lor⟩ := ex_gates g h d
  refine ⟨eq,both,fun a b => eq.trans (ex_shared_spread g h a b),
    eq.trans times,eq.trans land,eq.trans lor,eq.trans ops,?_⟩
  intro p sign
  have l : DistinctAxis Q e := (ir_iff.mp (ex_reconstruct g)).1
  have r : DistinctAxis R E := (ir_iff.mp (ex_reconstruct h)).1
  exact ⟨ir_carry_quadrance l r d (eq.mp p) sign,ir_carry_spread l r d (eq.mp p) sign⟩

#print axioms ex_gates
#print axioms ex_tests
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
