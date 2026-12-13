import NativeDirectionRead
import NativeDirectionMotions
import NativeDirectionDiagonal

/-! Test the numerical scale on a single line. The rest of the table
must send its entries to that line along the incidence pairing.
Exact reproduction, the constant row and sign are conclusions. -/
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

def Projects (Q : X → X → Prop) (e : X) (K : X → X → X → Prop) :=
  ∀ x y z, K x y z → ∃ a, Projective.pairing Q e x y a ∧ K a e z

def ScaleTest (Q : X → X → Prop) (e : X) (K : X → X → X → Prop) (b : Bool) :=
  ∀ a z, Radial Q e a → K a e z → Dual Q e b a e z

def Raw (K : X → X → X → Prop) :=
  (∀ x y, ∃ z, K x y z) ∧ ∃ e f, let Q := TableEdges K
    PlaneData Q e f ∧ Projects Q e K ∧ ∃ b, ScaleTest Q e K b

theorem calibrate (p : ReciprocalPanel Q e f i) (b : Bool) :
    Agree K (Dual Q e b) ↔
    (∀ x y, ∃ z, K x y z) ∧ Projects Q e K ∧ ScaleTest Q e K b := by
  constructor
  · intro a
    refine ⟨?_,?_,fun _ _ _ h => (a _ _ _).mp h⟩
    · intro x y
      obtain ⟨z,_,v,_⟩ := p.dual_value b x y
      exact ⟨z,(a _ _ _).mpr v⟩
    · intro x y z k
      obtain ⟨u,r⟩ := p.moves.pairing_exists p.reflection p.projection x y
      exact ⟨u,(p.pairing_iff _ _ _).mpr r,
        (a _ _ _).mpr ((p.column_graph r b z).mp ((a _ _ _).mp k))⟩
  · rintro ⟨tot,proj,test⟩ x y z
    have next {w : X} (k : K x y w) : Dual Q e b x y w := by
      obtain ⟨u,r,h⟩ := proj x y w k
      have pair := (p.pairing_iff _ _ _).mp r
      exact (p.column_graph pair b w).mpr (test u w (PencilMoves.gram_axis pair) h)
    refine ⟨next,fun d => ?_⟩
    obtain ⟨w,k⟩ := tot x y
    obtain ⟨_,_,_,one⟩ := p.dual_value b x y
    exact ((one w (next k)).trans (one z d).symm) ▸ k

theorem raw_iff : Raw K ↔ ∃ Q e f i b, Mobile Q e f i ∧ Agree K (Dual Q e b) := by
  constructor
  · rintro ⟨tot,e,f,h⟩
    obtain ⟨d,g,b,t⟩ := h
    obtain ⟨i,m⟩ := plane_iff.mp d
    exact ⟨_,e,f,i,b,m,(calibrate m.panel b).mpr ⟨tot,g,t⟩⟩
  · rintro ⟨Q,e,f,i,b,m,a⟩
    have s : Equivalent Q (TableEdges K) :=
      fun x y => (m.panel.table_edges b x y).trans (a.table x y).symm
    have n := m.transfer s
    obtain ⟨total,proj,test⟩ := (calibrate n.panel b (K:=K)).mp
      (fun x y z => (a x y z).trans (s.dual e b x y z))
    exact ⟨total,e,f,n.plane,proj,b,test⟩

theorem projective_iff : Raw K ↔ Basis.ProjectiveTable K := by
  constructor
  · intro k
    obtain ⟨Q,e,f,i,b,m,a⟩ := raw_iff.mp k
    have s : Equivalent Q (TableEdges K) :=
      fun x y => (m.panel.table_edges b x y).trans (a.table x y).symm
    exact ⟨e,f,i,recognize m.panel a,(mobile_iff.mp (m.transfer s)).2⟩
  · rintro ⟨e,f,i,r,c⟩
    obtain ⟨b,t⟩ := r.sign
    exact raw_iff.mpr ⟨_,e,f,i,b,mobile_iff.mpr ⟨r.geometry,c⟩,r.replay b t⟩

theorem Raw.output (k : Raw K) :
    ∃ e f i b, let Q := TableEdges K
      Mobile Q e f i ∧ Recognized K e f i ∧ (Pole K ↔ b=false) ∧ Agree K (Dual Q e b) := by
  obtain ⟨e,f,i,r,c⟩ := projective_iff.mp k
  have m := mobile_iff.mpr ⟨r.geometry,c⟩
  obtain ⟨b,t⟩ := r.sign
  exact ⟨e,f,i,b,m,r,t.1 (m.bootstrap.clean e),r.replay b t⟩

theorem raw_signed (m : Mobile Q e f i) (a : Flow.Channel Q e A) (b : Bool)
    (g : Agree K (Flow.Signed A b)) : Raw K :=
  raw_iff.mpr ⟨_,_,_,_,b,m,fun x y z => (g x y z).trans ((m.read a).arithmetic.signed b x y z)⟩

theorem single_channel : Raw K ↔ ∃ A b, Observed A ∧ Agree K (Flow.Signed A b) := by
  constructor
  · intro k
    obtain ⟨e,f,_,b,m,_,_,a⟩ := k.output
    have q := Basis.quad (TableEdges K) e
    exact ⟨_,b,observed_iff.mpr ⟨_,_,_,_,m,q⟩,
      fun x y z => (a x y z).trans ((m.read q).arithmetic.signed b x y z).symm⟩
  · rintro ⟨A,b,h,g⟩
    obtain ⟨_,_,_,_,m,a⟩ := observed_iff.mp h
    exact raw_signed m a b g

theorem Raw.solution (k : Raw K) :
    ∃ e f b, let Q := TableEdges K
      PlaneData Q e f ∧ Basis.Bootstrap Q e f ∧ Agree K (Recompute K) ∧
      (Pole K ↔ b=false) ∧ (∀ a, (∃ o, ConstantRow K o a) ↔ a=e) ∧
      (∀ x y, Movable K x y ↔ Diagonal K x y) ∧
      (∀ S, TableAction K S ↔ PairAction Q e f S) ∧
      ∀ A, Flow.Channel Q e A → Observed A ∧ Reading Q e A ∧ Agree K (Flow.Signed A b) ∧
        (∀ d, Raw (Flow.Signed A d) ∧ JointFull Q e K (Flow.Signed A d)) := by
  obtain ⟨e,f,i,b,m,r,t,a⟩ := k.output
  have u := m.bootstrap
  refine ⟨e,f,b,m.plane,u,r.again,t,r.unit,orbits m.panel b a u.definite,
    fun _ => action_iff m.panel u.clean b a,?_⟩
  intro A ch
  have read := m.read ch
  exact ⟨observed_iff.mpr ⟨_,_,_,_,m,ch⟩,read,
    fun x y z => (a x y z).trans (read.arithmetic.signed b x y z).symm,
    fun d => ⟨raw_signed m ch d (fun _ _ _ => Iff.rfl),
      (joint_full_iff m.panel b a d (read.arithmetic.signed d)).mpr (mobile_iff.mp m).2⟩⟩

#print axioms calibrate
#print axioms raw_iff
#print axioms projective_iff
#print axioms single_channel
#print axioms Raw.solution
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction
