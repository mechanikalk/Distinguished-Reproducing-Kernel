import NativeCodeReadback
import NativeCodeTransfer

/-! An exact recognition test on the observed tables. Any realizing
incidence is forced pointwise. Rebuilding from the decoded relation
reproduces the original observations and the recovery conditions. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
variable {X Y : Type} {Q : X → X → Prop} {R : Y → Y → Prop}
variable {e f i x y z w o u v : X} {a b c p q l : Y}

open NativeIncidencePlane (Bit)
variable {P : X → X → Prop} {K : X → X → X → Prop} {M : X → X → X → X → Prop}

structure Recovered (Q : X → X → Prop) (e f i : X) : Prop where
  inputs : Three Q e f i
  arithmetic : ArithmeticLaws Q e f
  inverse : ∀ x, Radial Q e x → (¬ Origin Q x ↔ ∃ y, Radial Q e y ∧ ¬ Origin Q y ∧
    Times Q e f x y e ∧ Times Q e f y x e ∧ (∀ w, Inverse Q e f x w ∨ Inverse Q e f w x → w=y) ∧
    ∀ b c d, Times Q e f y b c → Times Q e f x c d → b=d)
  signals : ∀ x, Idempotent Q e f x ↔ Bit Q e x
  metric : SignedMetricLaws Q e f
  originals : Membership Q e f i
  book : Axis.ConditionalBook Q e f i

theorem recover (h : Three Q e f i) : Recovered Q e f i :=
  ⟨h,h.drawing_arithmetic,h.inverse,h.idempotent_iff,h.mixed_metric,h.membership,
    Axis.conditional_iff.mpr (pressure_iff.mpr h)⟩

theorem Readback.restore (g : Readback Q P e f) (h : Three Q e f i) : Recovered P e f i :=
  recover (transfer_three h g.incidence)

def RealizesKernel (Q : X → X → Prop) (e f i : X) (K : X → X → X → Prop) :=
  Three Q e f i ∧ ∀ x y z, K x y z ↔ Compact Q e f x y z

def RealizesMeasures (Q : X → X → Prop) (e f i : X) (M : X → X → X → X → Prop) :=
  Three Q e f i ∧ ∀ x y q t, M x y q t ↔ Readings Q e f x y q t

theorem RealizesKernel.constant (g : RealizesKernel Q e f i K) (x z : X) :
    ConstantRow K x z ↔ Origin Q x ∧ z=e :=
  Iff.trans ⟨fun row y => (g.2 x y z).mp (row y),fun row y => (g.2 x y z).mpr (row y)⟩
    (constant_row g.1)

theorem RealizesKernel.read (g : RealizesKernel Q e f i K) : Readback Q (KernelEdges K) e f := by
  apply readback
  intro x y
  constructor
  · intro hit
    obtain ⟨_,_,m,_⟩ := compact_value g.1 x y
    exact ⟨_,e,(g.2 _ _ _).mpr m,(g.constant _ _).mpr ⟨(compact_zero g.1 m).mpr hit,rfl⟩⟩
  · rintro ⟨_,_,m,c⟩
    exact (compact_zero g.1 ((g.2 _ _ _).mp m)).mp ((g.constant _ _).mp c).1

theorem RealizesKernel.unique {a b c : X} (g : RealizesKernel Q e f i K)
    (s : RealizesKernel P a b c K) : e=a ∧ ∀ x y, Q x y ↔ P x y := by
  obtain ⟨o,ho,_⟩ := g.1.drawing_arithmetic.zero
  exact ⟨((s.constant o e).mp ((g.constant o e).mpr ⟨ho,rfl⟩)).2,
    fun x y => (g.read.incidence x y).trans (s.read.incidence x y).symm⟩

theorem kernel_recognition :
    (∃ Q, RealizesKernel Q e f i K) ↔
      Recovered (KernelEdges K) e f i ∧ ∀ x y z, K x y z ↔ Compact (KernelEdges K) e f x y z := by
  constructor
  · rintro ⟨Q,g⟩
    exact ⟨g.read.restore g.1,fun x y z => (g.2 _ _ _).trans (g.read.kernel true x y z)⟩
  · exact fun ⟨res,eq⟩ => ⟨_,res.inputs,eq⟩

theorem RealizesMeasures.read (g : RealizesMeasures Q e f i M) (all : AllDiagonals M) :
    Readback Q (MeasuredEdges M) e f := by
  have diag : AllDiagonals (Readings Q e f) := by
    intro x
    obtain ⟨q,t,r⟩ := all x
    exact ⟨_,_,(g.2 x x q t).mp r⟩
  apply readback
  intro x y
  apply ((measurement_return g.1).mpr diag x y).trans
  exact ⟨fun ⟨q,t,a,m,d⟩ => ⟨q,t,a,(g.2 _ _ _ _).mpr m,(g.2 _ _ _ _).mpr d⟩,
    fun ⟨q,t,a,m,d⟩ => ⟨q,t,a,(g.2 _ _ _ _).mp m,(g.2 _ _ _ _).mp d⟩⟩

theorem measure_recognition (all : AllDiagonals M) :
    (∃ Q, RealizesMeasures Q e f i M) ↔
      Recovered (MeasuredEdges M) e f i ∧ TripleDefinite (MeasuredEdges M) e f ∧
        ∀ x y q t, M x y q t ↔ Readings (MeasuredEdges M) e f x y q t := by
  constructor
  · rintro ⟨Q,g⟩
    have r := g.read all
    have res := r.restore g.1
    have eq := fun x y q t => (g.2 x y q t).trans (r.metric true x y q t)
    have diag : AllDiagonals (Readings (MeasuredEdges M) e f) := by
      intro x
      obtain ⟨q,t,d⟩ := all x
      exact ⟨q,t,(eq x x q t).mp d⟩
    exact ⟨res,res.inputs.no_loop_iff_triple.mp ((diagonal_iff res.inputs).mp diag),eq⟩
  · exact fun ⟨res,_,eq⟩ => ⟨_,res.inputs,eq⟩

#print axioms recover
#print axioms RealizesKernel.unique
#print axioms kernel_recognition
#print axioms measure_recognition
end Concise.NativeIncidenceDiagram.LocalBook.Profile
