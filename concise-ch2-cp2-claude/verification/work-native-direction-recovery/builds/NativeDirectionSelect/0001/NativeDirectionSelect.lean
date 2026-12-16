import NativeDirectionTable
import NativeDirectionOrient

/-! The unit can be read from a constant row. A central table motion
of genuine period four then determines a turning without any input
imaginary unit. Its only other orientation is the reverse relation. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction
open Seed
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l m : X}

open Projective (quadrance spread metric)
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

def AxisAt (K : X → X → X → Prop) (e f : X) :=
  (∃ o, ConstantRow K o e) ∧ PlaneData (TableEdges K) e f

theorem Raw.at_axis (k : Raw K) (r : AxisAt K e f) :
    ∃ b, (Pole K ↔ b=false) ∧ Agree K (Dual (TableEdges K) e b) := by
  obtain ⟨_,_,_,b,_,u,t,a⟩ := k.output
  obtain rfl := (u.unit e).mp r.1
  exact ⟨b,t,a⟩

theorem orientation (d : PlaneData Q e f) (b : Bool) (a : Agree K (Dual Q e b))
    (sel : TableSelected K S) :
    (∃ i, S e i ∧ (∀ j, S e j ↔ j=i) ∧ Basis.Turning Q e f i ∧
      Mobile Q e f i ∧ Basis.Orbit Q e i ∧ PresentsPhase Q e f i S) ∧
    TableSelected K (Reverse S) ∧ (¬ ∀ x y, S x y ↔ S y x) ∧
    ∀ T, TableSelected K T ↔ (∀ x y, S x y ↔ T x y) ∨ (∀ x y, S x y ↔ T y x) := by
  obtain ⟨_,m⟩ := plane_iff.mp d
  have p := m.panel
  have clean := d.bootstrap.clean
  have g := (selected_iff p clean b a).mp sel
  obtain ⟨i,si⟩ := sel.1.total e
  have turn := turning_of_selected p clean g si
  exact ⟨⟨i,si,fun j => ⟨fun sj => unit_unique p clean g sj si,fun eq => eq.symm ▸ si⟩,
    turn,mobile_iff.mpr ⟨geometric_iff.mpr turn.panel,(mobile_iff.mp m).2⟩,
    ⟨S,bridge_of_pair p g.1.1,si⟩,(central_phase p clean g.1 si).2⟩,
    (selected_iff p clean b a).mpr (inverse_selected g),selection_asymmetric p g,
    fun T => (selected_iff p clean b a).trans (selection_exact p clean g T)⟩

theorem turn_iff (d : PlaneData Q e f) (b : Bool) (a : Agree K (Dual Q e b)) :
    Basis.Turning Q e f i ↔ ∃ S, TableSelected K S ∧ S e i := by
  refine ⟨fun t => ⟨_,(selected_iff t.panel d.bootstrap.clean b a).mpr
    (selected_phase t d.bootstrap.clean),selected_unit t⟩,?_⟩
  rintro ⟨_,sel,u⟩
  obtain ⟨_,_,one,t,_⟩ := (orientation d b a sel).1
  exact ((one i).mp u).symm ▸ t

theorem Raw.orient (k : Raw K) (r : AxisAt K e f) (sel : TableSelected K S) :
    ∃ i, let Q := TableEdges K
      S e i ∧ (∀ j, S e j ↔ j=i) ∧ Basis.Turning Q e f i ∧
      Mobile Q e f i ∧ Basis.Orbit Q e i ∧ PresentsPhase Q e f i S := by
  obtain ⟨b,_,a⟩ := k.at_axis r
  exact (orientation r.2 b a sel).1

theorem Raw.two (k : Raw K) (sel : TableSelected K S) :
    TableSelected K (Reverse S) ∧ (¬ ∀ x y, S x y ↔ S y x) ∧
    ∀ T, TableSelected K T ↔ (∀ x y, S x y ↔ T x y) ∨ (∀ x y, S x y ↔ T y x) := by
  obtain ⟨_,_,_,b,m,_,_,a⟩ := k.output
  exact (orientation m.plane b a sel).2

theorem reading_turn (m : Mobile Q e f i) (ho : Origin Q o) (ch : Flow.Channel Q e A)
    (b : Bool) (a : Agree K (Dual Q e b)) :
    Basis.Matches A o e i ↔ ∃ S, TableSelected K S ∧ S e i := by
  apply Iff.trans _ (turn_iff m.plane b a)
  constructor
  · rintro ⟨_,u,v⟩
    exact ⟨m.panel,Basis.turn_of_equal m.panel ((Basis.reading_radius m.panel ho ch u v).mp rfl)⟩
  · intro t
    obtain ⟨s,sel,u⟩ := (turn_iff m.plane b a).mp t
    have g := (selected_iff m.panel m.bootstrap.clean b a).mp sel
    have eq := Basis.equal_of_motion m.panel ⟨s,bridge_of_pair m.panel g.1.1,u⟩
    have total := (show Observed A from observed_iff.mpr ⟨_,_,_,_,m,ch⟩).1
    obtain ⟨z,h⟩ := total o e
    obtain ⟨w,l⟩ := total o i
    exact ⟨z,h,((Basis.reading_radius m.panel ho ch h l).mpr eq).symm ▸ l⟩

#print axioms orientation
#print axioms turn_iff
#print axioms Raw.orient
#print axioms Raw.two
#print axioms reading_turn
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction
