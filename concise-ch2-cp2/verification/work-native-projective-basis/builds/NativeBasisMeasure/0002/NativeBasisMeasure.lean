import NativeBasisRadius
import NativeBasisUnit
import NativeBasisColumn

/-! Read the unit circle and the first column at the origin.
The observations may be either compact quadrance or compact spread.
Existence of readings away from the tested pairs is a conclusion. -/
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


def Matches (A : X → X → X → Prop) (o x y : X) := ∃ b, A o x b ∧ A o y b

def Column (Q : X → X → Prop) (e o : X) (A : X → X → X → Prop) :=
  ∀ x, Same Q e e x → ∃ y, Radial Q e y ∧ Matches A o x y

structure Measured (Q : X → X → Prop) (e f i o : X) (A : X → X → X → Prop) : Prop where
  geometry : Geometric Q e f i
  origin : Origin Q o
  channel : Channel Q e A
  equal : Matches A o e i
  column : Column Q e o A
  cover : Coverage Q e i
  limits : SelectedLimits Q e f i

/-- The sole external relation is the untagged table A. -/
def RecognizedReading (A : X → X → X → Prop) :=
  ∃ e f i o, Measured (Flow.Contact A) e f i o A

theorem Measured.turning (m : Measured Q e f i o A) : Turning Q e f i := by
  have p := geometric_iff.mp m.geometry
  obtain ⟨_,u,v⟩ := m.equal
  exact ⟨p,turn_of_equal p ((reading_radius p m.origin m.channel u v).mp rfl)⟩

theorem Measured.basic (m : Measured Q e f i o A) : Basic Q e f i :=
  m.turning.basic m.limits

theorem Measured.inputs (m : Measured Q e f i o A) : Three Q e f i :=
  geometric_limits.mp ⟨m.geometry,point_finish m.basic m.limits,fun x y rx ry edge =>
    (m.cover x y rx ry edge).imp (visits_iff m.basic x).mp (visits_iff m.basic y).mp,
    keep_slices m.basic m.limits⟩

theorem Measured.reached (m : Measured Q e f i o A) : ReachedStep Q e f i := by
  apply (column_iff m.inputs).mp
  intro x hx
  obtain ⟨y,ry,_,u,v⟩ := m.column x hx
  obtain ⟨t,tx,ty⟩ := (reading_radius m.basic.panel m.origin m.channel u v).mp rfl
  exact ⟨y,t,ry,tx,ty⟩

theorem readings (h : Three Q e f i) (r : ReachedStep Q e f i) (a : Channel Q e A)
    (x y : X) : ∃ b, A x y b := by
  obtain ⟨q,t,g⟩ := Flow.available (panel_of_three h) (reached_no_loop h r) x y
  exact a.elim (fun qu => ⟨q,(qu _ _ _).mpr ⟨t,g⟩⟩) (fun sp => ⟨t,(sp _ _ _).mpr ⟨q,g⟩⟩)

theorem match_all (h : Three Q e f i) (r : ReachedStep Q e f i)
    (ho : Origin Q o) (a : Channel Q e A) (x : X) : ∃ y, Radial Q e y ∧ Matches A o x y := by
  obtain ⟨y,t,ry,tx,ty⟩ := all_radii h r x
  exact ⟨y,ry,(same_radius (panel_of_three h) ho a x y
    (readings h r a o x) (readings h r a o y)).mpr ⟨t,tx,ty⟩⟩

theorem measured_iff : Measured Q e f i o A ↔
    Three Q e f i ∧ ReachedStep Q e f i ∧ Origin Q o ∧ Channel Q e A := by
  refine ⟨fun m => ⟨m.inputs,m.reached,m.origin,m.channel⟩,?_⟩
  rintro ⟨h,r,ho,a⟩
  obtain ⟨g,act,c,l⟩ := intrinsic_iff.mpr h
  have p := panel_of_three h
  exact ⟨g,ho,a,(same_radius p ho a e i (readings h r a o e) (readings h r a o i)).mpr
    (equal_of_motion p act),fun x _ => match_all h r ho a x,c,l⟩

theorem transfer_reached (h : Three Q e f i) (s : Equivalent Q P) :
    ReachedStep Q e f i ↔ ReachedStep P e f i := by
  have j := transfer_three h s
  have u : RealizesKernel Q e f i (Dual Q e true) :=
    ⟨h,(panel_of_three h).dual_iff true⟩
  have v : RealizesKernel P e f i (Dual Q e true) :=
    ⟨j,fun x y z => (s.dual e true x y z).trans ((panel_of_three j).dual_iff true x y z)⟩
  exact (reach_iff u).symm.trans (reach_iff v)

theorem Measured.transfer (m : Measured Q e f i o A) (s : Equivalent Q P) :
    Measured P e f i o A :=
  measured_iff.mpr ⟨transfer_three m.inputs s,(transfer_reached m.inputs s).mp m.reached,
    (s.origin o).mp m.origin,m.channel.transfer s⟩

theorem Measured.feedback (m : Measured Q e f i o A) : Measured (Flow.Contact A) e f i o A :=
  m.transfer (Flow.channel_recovery m.inputs m.reached m.channel).1.contact

theorem recognition : RecognizedReading A ↔
    ∃ Q e f i, Three Q e f i ∧ ReachedStep Q e f i ∧ Channel Q e A := by
  refine ⟨fun ⟨_,_,_,_,m⟩ => ⟨_,_,_,_,m.inputs,m.reached,m.channel⟩,?_⟩
  rintro ⟨Q,e,f,i,h,r,a⟩
  obtain ⟨o,ho⟩ := (panel_of_three h).reflection.origin
  exact ⟨e,f,i,o,(measured_iff.mpr ⟨h,r,ho,a⟩).feedback⟩

#print axioms Measured.basic
#print axioms Measured.reached
#print axioms measured_iff
#print axioms Measured.feedback
#print axioms recognition
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis
