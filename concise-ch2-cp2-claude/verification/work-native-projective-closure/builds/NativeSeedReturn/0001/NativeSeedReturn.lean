import NativeSeedGeometric
import NativeSeedCubeCalibration
import NativeSeedIterationSquare

/-! A recognition test for a raw table of either sign. Recover the
unit from its constant row and recover incidence from the whole table.
All successful calibrations regenerate the same table entry by entry. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r t u v l m : X}

open Projective (Mark RecEquations exponent)
variable {K L : X → X → X → Prop} {s : Bool}

def Agree (K L : X → X → X → Prop) := ∀ x y z, K x y z ↔ L x y z

namespace Agree
variable (g : Agree K L)
include g

theorem row (x y : X) : ConstantRow K x y ↔ ConstantRow L x y :=
  forall_congr' fun z => g x z y

theorem edges : Equivalent (KernelEdges K) (KernelEdges L) :=
  fun x y => exists_congr fun z => exists_congr fun w => and_congr (g x y z) (g.row z w)

theorem pole : Pole K ↔ Pole L :=
  exists_congr fun o => exists_congr fun a => and_congr (g.row o a) (g.edges a a)

theorem table : Equivalent (TableEdges K) (TableEdges L) :=
  fun x y => or_congr (and_congr g.pole (Equivalent.negative g.edges x y))
    (and_congr (not_congr g.pole) (g.edges x y))

theorem sign (e : X) (s : Bool) (a : SignAt K e s) : SignAt L e s :=
  ⟨fun clear => g.pole.symm.trans (a.1 (fun hit => clear ((g.table e e).mp hit))),
   fun loop x z axis hit => (g.table.dual _ _ _ _ _).mp (a.2 ((g.table e e).mpr loop) x z
     ((g.table.radial e x).mpr axis) ((g _ _ _).mpr hit))⟩
end Agree

def Generated (K : X → X → X → Prop) :=
  ∃ Q e f i s, Geometric Q e f i ∧ Agree K (Dual Q e s)

structure Recognized (K : X → X → X → Prop) (e f i : X) : Prop where
  unit : ∀ a, (∃ o, ConstantRow K o a) ↔ a=e
  geometry : Geometric (TableEdges K) e f i
  sign : ∃ s, SignAt K e s
  replay : ∀ s, SignAt K e s → Agree K (Dual (TableEdges K) e s)

theorem recognize (h : ReciprocalPanel Q e f i) (a : Agree K (Dual Q e s)) :
    Recognized K e f i := by
  have d : Equivalent Q (TableEdges K) :=
    fun x y => (h.table_edges s x y).trans (a.table x y).symm
  have rev : Agree (Dual Q e s) K := fun x y z => (a x y z).symm
  refine ⟨fun b => (exists_congr fun o => a.row o b).trans (h.table_unit s b),
    d.geometric (geometric_iff.mpr h),⟨s,rev.sign e s (h.sign_at s)⟩,?_⟩
  intro b sb x y z
  exact (a x y z).trans ((h.calibrated s b (a.sign e b sb) x y z).trans
    (rev.table.dual e b x y z))

theorem Recognized.again (r : Recognized K e f i) : Agree K (Recompute K) := by
  intro x y z
  constructor
  · intro hit
    obtain ⟨o,c⟩ := (r.unit e).mpr rfl
    obtain ⟨b,hb⟩ := r.sign
    exact ⟨o,e,b,c,hb,(r.replay b hb x y z).mp hit⟩
  · rintro ⟨o,b,t,c,test,d⟩
    obtain rfl := (r.unit b).mp ⟨o,c⟩
    exact (r.replay t test x y z).mpr d

theorem generated_iff : Generated K ↔ ∃ e f i, Recognized K e f i := by
  constructor
  · rintro ⟨_,_,_,_,_,g,j⟩
    exact ⟨_,_,_,recognize (geometric_iff.mp g) j⟩
  · rintro ⟨e,f,i,r⟩
    obtain ⟨s,t⟩ := r.sign
    exact ⟨_,_,_,_,s,r.geometry,r.replay s t⟩

/-- Recursion and exponentiation have the same obstruction.
Absence of self-incidence on the marked grids is sufficient. -/
structure Recovery (Q : X → X → Prop) (e f : X) : Prop where
  scalar : RingLaws Q e
  measurement : Projective.Measurements Q e
  sums : ∀ x y z, IntrinsicSum Q x y z ↔ AddPoint Q e f x y z
  representation : ∀ x y z, Projective.pairing Q e x y z ↔ Pairing Q e f x y z
  powers : NoReturn Q e ↔ ∀ a x, Radial Q e a → Mark Q e x → AxisValue Q e (exponent Q e a x)
  recursion : NoReturn Q e ↔ ∀ v : X, ∀ act : X → X → X → Prop, ∃ R, RecEquations Q e v act R
  increments : ∀ u t, Projective.plus Q e e e u → Projective.plus Q e u e t →
    NoReturn Q e → ∀ a z, exponent Q e a t z ↔ Cube Q e a z
  transitions : ∀ s x y, AxisValue Q e (Dual Q e s x y)
  incidence : ∀ s, Equivalent Q (TableEdges (Dual Q e s))
  reproduce : ∀ s, Agree (Dual Q e s) (Recompute (Dual Q e s))

theorem ReciprocalPanel.recover (h : ReciprocalPanel Q e f i) : Recovery Q e f :=
  ⟨h.ring,h.measurements,fun x y z => (h.incidence.intrinsic_sum h.movements x y z).symm,
   h.pairing_iff,h.return_iff_values,h.return_iff_recursion,
   fun _ _ u t clean _ _ => h.exponent_three clean u t,h.dual_value,h.table_edges,
   fun s x y z => (h.recompute s x y z).symm⟩

theorem bootstrap (k : Generated K) : ∃ e f i, Recognized K e f i ∧ Agree K (Recompute K) ∧
    Recovery (TableEdges K) e f := by
  obtain ⟨_,_,_,r⟩ := generated_iff.mp k
  exact ⟨_,_,_,r,r.again,(geometric_iff.mp r.geometry).recover⟩

#print axioms generated_iff
#print axioms bootstrap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
