import NativeGenerationPlane

/-! Derive the unit from constant rows. The two measurements are now
defined on the kernel alone. They return the entries with the original
sign and regenerate the conditions for either sign. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation
open Seed Direction
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l : X}

open Projective (quadrance spread metric)
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

def State (K : X → X → X → Prop) :=
  ∃ e f b, let Q := TableEdges K
    Planar Q e f ∧ Calibration Q e K b

def ReadQ (K : X → X → X → Prop) (x y q : X) :=
  ∃ o e, ConstantRow K o e ∧ Distance (TableEdges K) e true x y q

def ReadS (K : X → X → X → Prop) (x y t : X) :=
  ∃ o e, ConstantRow K o e ∧ Angle (TableEdges K) e true x y t

theorem state_iff : State K ↔ Raw K := by
  constructor
  · rintro ⟨e,f,b,h,test⟩
    obtain ⟨i,m⟩ := Direction.plane_iff.mp (planar_iff.mp h)
    exact raw_iff.mpr ⟨_,e,f,i,b,m,(calibration_iff m b).mp test⟩
  · intro k
    obtain ⟨e,f,_,b,m,_,_,a⟩ := k.output
    exact ⟨e,f,b,planar_iff.mpr m.plane,(calibration_iff m b).mpr a⟩

theorem reads (r : Recognized K e f i) :
    Agree (ReadQ K) (Distance (TableEdges K) e true) ∧
    Agree (ReadS K) (Angle (TableEdges K) e true) := by
  obtain ⟨o,row⟩ := (r.unit e).mpr rfl
  have test (U : X → X → X → X → Prop) (x y z : X) :
      (∃ w a, ConstantRow K w a ∧ U a x y z) ↔ U e x y z :=
    ⟨fun ⟨w,a,k,h⟩ => (r.unit a).mp ⟨w,k⟩ ▸ h,fun h => ⟨o,e,row,h⟩⟩
  exact ⟨test (fun a => Distance (TableEdges K) a true),test (fun a => Angle (TableEdges K) a true)⟩

theorem State.solution (k : State K) :
    ∃ e f b, let Q := TableEdges K
      Planar Q e f ∧ Agree K (Recompute K) ∧ (Pole K ↔ b=false) ∧
      Agree (ReadQ K) (quadrance Q e true) ∧ Agree (ReadS K) (spread Q e true) ∧
      ∀ A, Produced Q e A → FromReading Q e A ∧ Agree K (Flow.Signed A b) ∧
        (∀ d, State (Flow.Signed A d)) ∧
        ∀ j, Equator A j ↔ ∃ S, TableSelected K S ∧ S e j := by
  obtain ⟨e,f,i,b,m,r,t,a⟩ := (state_iff.mp k).output
  obtain ⟨q,s⟩ := reads r
  refine ⟨e,f,b,planar_iff.mpr m.plane,r.again,t,
    fun x y z => (q x y z).trans (distance_iff m.panel true x y z),
    fun x y z => (s x y z).trans (angle_iff m.panel true x y z),?_⟩
  intro A u
  have ch := (produced_iff m.panel).mp u
  exact ⟨m.recover ch,(calibration_channel m ch b).mp ((calibration_iff m b).mpr a),
    fun d => state_iff.mpr (raw_iff.mpr ⟨_,e,f,i,d,m,(m.read ch).arithmetic.signed d⟩),
    fun _ => equator_selection m ch b a⟩

theorem State.arithmetic (k : State K) :
    Computation (ReadQ K) ∧ Computation (ReadS K) ∧
    ∃ b, (Pole K ↔ b=false) ∧ Agree K (Flow.Signed (ReadQ K) b) ∧
      Agree K (Flow.Signed (ReadS K) b) ∧
      ∀ j, Equator (ReadQ K) j ↔ Equator (ReadS K) j := by
  obtain ⟨e,f,b,h,_,pole,q,s,test⟩ := k.solution
  obtain ⟨_,m⟩ := Direction.plane_iff.mp (planar_iff.mp h)
  obtain ⟨u,uq,_,matchQ⟩ := test _ ((produced_iff m.panel).mpr (.inl q))
  obtain ⟨v,vs,_,matchS⟩ := test _ ((produced_iff m.panel).mpr (.inr s))
  exact ⟨u.operations,v.operations,b,pole,uq,vs,fun j => (matchQ j).trans (matchS j).symm⟩

#print axioms State
#print axioms state_iff
#print axioms reads
#print axioms State.solution
#print axioms State.arithmetic
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation
