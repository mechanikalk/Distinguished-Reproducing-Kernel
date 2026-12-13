import NativeSeedCubeRecovery

/-! One input column calibrates the exceptional case where the unit
is incident with itself. Even when both signs pass calibration they
must agree at every pair of inputs. -/
set_option genInjectivity false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidencePlane (Origin Radial Plus Times Pairing AddPoint Same)
open PencilMoves (zero_axis product_axis signed_axis gram_axis)
variable {X : Type} {Q : X → X → Prop} {e f i o x y z w a b c d u v k t : X} {s : Bool}

/-- Usually one diagonal test suffices. For a self-incident unit,
only the readings on the marked axis against the unit are consulted. -/
def SignAt (K : X → X → X → Prop) (e : X) (s : Bool) :=
  (¬ TableEdges K e e → (Pole K ↔ s=false)) ∧
  (TableEdges K e e → ∀ a z, Radial (TableEdges K) e a →
    K a e z → Dual (TableEdges K) e s a e z)

def Recompute (K : X → X → X → Prop) (x y z : X) :=
  ∃ o e s, ConstantRow K o e ∧ SignAt K e s ∧ Dual (TableEdges K) e s x y z

namespace ReciprocalPanel
variable (h : ReciprocalPanel Q e f i)
include h

theorem column_graph (pair : Pairing Q e f x y a) (s : Bool) (z : X) :
    Dual Q e s x y z ↔ Dual Q e s a e z := by
  obtain ⟨_,p,r,pr⟩ := h.toPanel
  obtain ⟨_,ho⟩ := r.origin
  have unit := h.column ho (p.on_axis (.inl rfl) ho) (gram_axis pair)
  have eq (t : X) : Projective.pairing Q e x y t ↔ Projective.pairing Q e a e t := by
    apply (h.pairing_iff _ _ _).trans
    apply Iff.trans _ (h.pairing_iff _ _ _).symm
    exact ⟨fun g => p.pairing_unique r pr pair g ▸ unit,
      fun g => p.pairing_unique r pr unit g ▸ pair⟩
  exact exists_congr fun _ => and_congr (exists_congr fun t => and_congr (eq t) Iff.rfl) Iff.rfl

theorem sign_at (s : Bool) : SignAt (Dual Q e s) e s :=
  ⟨fun clear => h.table_sign (fun hit => clear ((h.table_edges s _ _).mp hit)) s,
    fun _ _ _ _ => ((h.table_edges s).dual _ _ _ _ _).mp⟩

theorem calibrated (s b : Bool) (test : SignAt (Dual Q e s) e b) (x y z : X) :
    Dual Q e s x y z ↔ Dual (TableEdges (Dual Q e s)) e b x y z := by
  have eq := h.table_edges s
  apply Iff.trans _ (eq.dual e b x y z)
  have forward (u : X) (read : Dual Q e s x y u) : Dual Q e b x y u := by
    rcases h.unit_split with self|clean
    · obtain ⟨a,pair⟩ := h.moves.pairing_exists h.reflection h.projection x y
      have axis := (eq.radial e a).mp (gram_axis pair)
      have entry := (h.column_graph pair s u).mp read
      exact (h.column_graph pair b u).mpr ((eq.dual _ _ _ _ _).mpr
        (test.2 ((eq _ _).mp self) a u axis entry))
    · have signs := (h.table_sign clean s).symm.trans (test.1 (fun hit => clean ((eq _ _).mpr hit)))
      have same : s=b := by
        cases s <;> cases b
        · rfl
        · exact Bool.noConfusion (signs.mp rfl)
        · exact Bool.noConfusion (signs.mpr rfl)
        · rfl
      exact same ▸ read
  refine ⟨forward z,?_⟩
  intro entry
  obtain ⟨_,_,read,_⟩ := h.dual_value s x y
  exact h.dual_unique (forward _ read) entry ▸ read

theorem recompute (s : Bool) (x y z : X) :
    Recompute (Dual Q e s) x y z ↔ Dual Q e s x y z := by
  constructor
  · rintro ⟨_,_,b,row,test,value⟩
    obtain rfl := ((h.dual_constant s _ _).mp row).2
    exact (h.calibrated s b test _ _ _).mpr value
  · intro g
    obtain ⟨_,ho⟩ := h.reflection.origin
    exact ⟨_,e,s,(h.dual_constant s _ _).mpr ⟨ho,rfl⟩,h.sign_at s,((h.table_edges s).dual _ _ _ _ _).mp g⟩

#print axioms SignAt
#print axioms Recompute
#print axioms column_graph
#print axioms sign_at
#print axioms calibrated
#print axioms recompute
end ReciprocalPanel
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed

