import NativeFlowCompletion

/-! The six operation graphs take just one untagged table as input.
A point on the marked ray is an exponent index. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow
open Seed
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l m : X}

open Projective (Mark exponent)
variable {A : X → X → X → Prop}

def Evaluate (A : X → X → X → Prop) (op : (X → X → Prop) → X → X → X → X → Prop)
    (x y z : X) := ∃ a, UnitMark A a ∧ op (Contact A) a x y z

def Invert (A : X → X → X → Prop) (x y : X) :=
  ∃ a, UnitMark A a ∧ Projective.inverse (Contact A) a x y

def Signed (A : X → X → X → Prop) (s : Bool) (x y z : X) :=
  ∃ a, UnitMark A a ∧ Dual (Contact A) a s x y z

structure Arithmetic (Q : X → X → Prop) (e : X) (A : X → X → X → Prop) : Prop where
  plus : Agree (Evaluate A Projective.plus) (Projective.plus Q e)
  minus : Agree (Evaluate A Projective.minus) (Projective.minus Q e)
  times : Agree (Evaluate A Projective.times) (Projective.times Q e)
  powers : Agree (Evaluate A Projective.exponent) (Projective.exponent Q e)
  both : Agree (Evaluate A Projective.both) (Projective.both Q e)
  either : Agree (Evaluate A Projective.either) (Projective.either Q e)
  inverse : ∀ x y, Invert A x y ↔ Projective.inverse Q e x y
  signed : ∀ b, Agree (Signed A b) (Dual Q e b)

theorem identify (unit : ∀ a, UnitMark A a ↔ a=e) (T : X → Prop) :
    (∃ a, UnitMark A a ∧ T a) ↔ T e :=
  ⟨fun ⟨a,g,t⟩ => (unit a).mp g ▸ t,fun t => ⟨e,(unit _).mpr rfl,t⟩⟩

theorem arithmetic (s : Equivalent Q (Contact A)) (unit : ∀ a, UnitMark A a ↔ a=e) :
    Arithmetic Q e A := by
  have get (op : (X → X → Prop) → X → X → X → X → Prop)
      (eq : ∀ x y z, op Q e x y z ↔ op (Contact A) e x y z) :
      Agree (Evaluate A op) (op Q e) :=
    fun x y z => (identify unit (fun a => op (Contact A) a x y z)).trans (eq x y z).symm
  exact ⟨get _ (s.plus e),get _ (s.minus e),get _ (s.times e),get _ (s.exponent e),
    get _ (s.both e),get _ (s.either e),
    fun x y => (identify unit (fun a => Projective.inverse (Contact A) a x y)).trans
      (s.inverse e x y).symm,
    fun b x y z => (identify unit (fun a => Dual (Contact A) a b x y z)).trans
      (s.dual e b x y z).symm⟩

theorem bootstrap (a : Admitted A) :
    ∃ e f, (∀ x, UnitMark A x ↔ x=e) ∧ Arithmetic (Contact A) e A ∧
      Recovery (Contact A) e f ∧ RingLaws (Contact A) e ∧
      (∀ x j, Radial (Contact A) e x → Mark (Contact A) e j →
        AxisValue (Contact A) e (Evaluate A exponent x j)) ∧
      Filled (Rebuild A) ∧ Equivalent (Contact A) (MeasuredEdges (Rebuild A)) ∧
      ∀ x y q t, Fill (Rebuild A) x y q t ↔ Rebuild A x y q t := by
  obtain ⟨e,f,unit,r,pow,m,s,fixed⟩ := from_channel a
  have ar := arithmetic (fun _ _ => Iff.rfl) unit
  refine ⟨e,f,unit,ar,r,r.scalar,?_,m,s,fixed⟩
  intro x j rx mark
  obtain ⟨z,rz,v,k⟩ := pow _ _ rx mark
  exact ⟨z,rz,(ar.powers _ _ _).mpr v,fun b t => k b ((ar.powers _ _ _).mp t)⟩

#print axioms arithmetic
#print axioms bootstrap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow
