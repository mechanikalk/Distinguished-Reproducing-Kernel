import NativeBasisDefinite

/-! Starting with incidence and a column of the projective construction,
compute the normalized pair, then recover the operation graphs using
only that pair. No assumption on which coordinate gives the original
column is required. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis
open Seed
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l m : X}

open Flow (Contact Channel Arithmetic UnitMark Decodes Signed)
open Projective (quadrance spread)
variable {A K : X → X → X → Prop}

open Projective (Mark exponent metric)
variable {M : X → X → X → X → Prop}

def Read (M : X → X → X → X → Prop) (op : (X → X → Prop) → X → X → X → X → Prop)
    (x y z : X) := ∃ a, ReadingUnit M a ∧ op (MeasuredEdges M) a x y z

def Reciprocal (M : X → X → X → X → Prop) (x y : X) :=
  ∃ a, ReadingUnit M a ∧ Projective.inverse (MeasuredEdges M) a x y

def Kernel (M : X → X → X → X → Prop) (b : Bool) (x y z : X) :=
  ∃ a, ReadingUnit M a ∧ Dual (MeasuredEdges M) a b x y z

structure Derived (Q : X → X → Prop) (e : X) (M : X → X → X → X → Prop) : Prop where
  incidence : Equivalent Q (MeasuredEdges M)
  unit : ∀ a, ReadingUnit M a ↔ a=e
  plus : Agree (Read M Projective.plus) (Projective.plus Q e)
  minus : Agree (Read M Projective.minus) (Projective.minus Q e)
  times : Agree (Read M Projective.times) (Projective.times Q e)
  powers : Agree (Read M exponent) (exponent Q e)
  both : Agree (Read M Projective.both) (Projective.both Q e)
  either : Agree (Read M Projective.either) (Projective.either Q e)
  inverse : ∀ x y, Reciprocal M x y ↔ Projective.inverse Q e x y
  dual : ∀ b, Agree (Kernel M b) (Dual Q e b)

theorem derive (s : Equivalent Q (MeasuredEdges M)) (unit : ∀ a, ReadingUnit M a ↔ a=e) :
    Derived Q e M := by
  have pick (T : X → Prop) : (∃ a, ReadingUnit M a ∧ T a) ↔ T e :=
    ⟨fun ⟨a,g,t⟩ => (unit a).mp g ▸ t,fun t => ⟨e,(unit _).mpr rfl,t⟩⟩
  have get (op : (X → X → Prop) → X → X → X → X → Prop)
      (eq : ∀ x y z, op Q e x y z ↔ op (MeasuredEdges M) e x y z) :
      Agree (Read M op) (op Q e) :=
    fun x y z => (pick (fun a => op (MeasuredEdges M) a x y z)).trans (eq x y z).symm
  exact ⟨s,unit,get _ (s.plus e),get _ (s.minus e),get _ (s.times e),get _ (s.exponent e),
    get _ (s.both e),get _ (s.either e),
    fun x y => (pick (fun a => Projective.inverse (MeasuredEdges M) a x y)).trans (s.inverse e x y).symm,
    fun b x y z => (pick (fun a => Dual (MeasuredEdges M) a b x y z)).trans (s.dual e b x y z).symm⟩

structure Bootstrap (Q : X → X → Prop) (e f : X) : Prop where
  definite : TripleDefinite Q e f
  norms : NormSum Q e f
  clean : ∀ x, ¬ Q x x
  full : Filled (metric Q e true)
  fixed : ∀ x y q t, Fill (metric Q e true) x y q t ↔ metric Q e true x y q t
  decoded : Derived Q e (metric Q e true)
  laws : RingLaws Q e
  powers : ∀ x j, Radial Q e x → Mark Q e j →
    AxisValue Q e (Read (metric Q e true) exponent x j)
  return_laws : Recovery (MeasuredEdges (metric Q e true)) e f

theorem bootstrap (g : Geometric Q e f i) (h : Centered Q e) : Bootstrap Q e f := by
  have p := geometric_iff.mp g
  obtain ⟨d,sums⟩ := (centered_iff p).mp h
  have clean := no_loops p d
  have s := p.returns clean
  have partialRead : PartialReadings (metric Q e true) e f i :=
    ⟨s.geometric g,fun a => (s.metric _ _ _ _ _ _).mp a⟩
  have ar := derive s partialRead.label
  obtain ⟨_,fixed,back,_⟩ := p.recover_metric clean
  refine ⟨d,sums,clean,?_,fixed,ar,p.ring,?_,back⟩
  · intro x y
    obtain ⟨q,t,m⟩ := Flow.available p clean x y
    obtain ⟨l,r⟩ := p.measurements.unique _ _ _ _ _ m
    exact ⟨q,t,m,fun a b n => ⟨(l a).mp ⟨b,n⟩,(r b).mp ⟨a,n⟩⟩⟩
  · intro x j rx mj
    obtain ⟨z,rz,m,u⟩ := p.return_iff_values.mp (p.no_return clean) x j rx mj
    exact ⟨z,rz,(ar.powers _ _ _).mpr m,fun a v => u a ((ar.powers _ _ _).mp v)⟩

theorem from_column (g : Geometric Q e f i) (ho : Origin Q o) (a : Channel Q e A) :
    Column Q e o A ↔ Bootstrap Q e f := by
  have p := geometric_iff.mp g
  exact ⟨fun col => bootstrap g ((centered_iff p).mpr ((column_exact p ho a).mp col)),
    fun r => (column_exact p ho a).mpr ⟨r.definite,r.norms⟩⟩

theorem direct (m : Measured Q e f i o A) : Bootstrap Q e f :=
  (from_column m.geometry m.origin m.channel).mp m.column

#print axioms Derived
#print axioms bootstrap
#print axioms from_column
#print axioms direct
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis
