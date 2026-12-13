import NativeDirectionTable

/-! A compact reading at the origin identifies the orbit of each
point for either signed table. A single correspondence works for
both signs. The comparison with motion only needs absence of loops. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction
open Seed
open NativeIncidencePlane (Origin Pairing)
variable {X : Type} {Q : X → X → Prop} {A K L : X → X → X → Prop} {e f i o : X}

section
variable (p : ReciprocalPanel Q e f i)
include p

theorem origin_value (clean : ∀ x, ¬ Q x x) (ch : Flow.Channel Q e A) (o x : X) :
    ∃ z, A o x z := by
  obtain ⟨q,t,m⟩ := Flow.available p clean o x
  exact ch.elim (fun a => ⟨q,(a _ _ _).mpr ⟨t,m⟩⟩) (fun a => ⟨t,(a _ _ _).mpr ⟨q,m⟩⟩)

theorem matches_movable_clean (clean : ∀ x, ¬ Q x x) (ho : Origin Q o)
    (ch : Flow.Channel Q e A) (b : Bool) (a : Agree K (Dual Q e b)) (x y : X) :
    Basis.Matches A o x y ↔ Movable K x y := by
  apply (Basis.same_radius p ho ch x y (origin_value p clean ch o x)
    (origin_value p clean ch o y)).trans
  apply (orbit_iff p (fun z _ => clean z) x y).symm.trans
  exact exists_congr fun _ => and_congr (action_iff p clean b a).symm Iff.rfl

variable (c : Basis.Centered Q e)
include c

theorem movable_diagonal (b : Bool) (a : Agree K (Dual Q e b)) (x y : X) :
    Movable K x y ↔ Diagonal K x y :=
  orbits p b a ((Basis.centered_iff p).mp c).1 x y

theorem matches_movable (ho : Origin Q o) (ch : Flow.Channel Q e A)
    (b : Bool) (a : Agree K (Dual Q e b)) (x y : X) :
    Basis.Matches A o x y ↔ Movable K x y :=
  matches_movable_clean p (Basis.no_loops p ((Basis.centered_iff p).mp c).1) ho ch b a x y

theorem movable_readings (ho : Origin Q o) (ch : Flow.Channel Q e A)
    (b : Bool) (a : Agree K (Dual Q e b)) (x y : X) :
    Movable K x y ↔ ∀ z, A o x z ↔ A o y z := by
  apply (matches_movable p c ho ch b a x y).symm.trans
  constructor
  · rintro ⟨u,hx,hy⟩ z
    have pair := (Basis.reading_radius p ho ch hx hy).mp rfl
    exact ⟨fun g => ((Basis.reading_radius p ho ch g hy).mpr pair).symm ▸ hy,
      fun g => (Basis.reading_radius p ho ch hx g).mpr pair ▸ hx⟩
  · intro same
    obtain ⟨z,hx⟩ := origin_value p (Basis.no_loops p ((Basis.centered_iff p).mp c).1) ch o x
    exact ⟨z,hx,(same z).mp hx⟩

theorem joint_radius (ho : Origin Q o) (ch : Flow.Channel Q e A)
    (b : Bool) (a : Agree K (Dual Q e b)) (d : Bool) (g : Agree L (Dual Q e d)) (x y : X) :
    Basis.Matches A o x y ↔ ∃ S, TableAction K S ∧ TableAction L S ∧ S x y := by
  apply (matches_movable p c ho ch b a x y).trans
  have fresh : NoReturn Q e := p.no_return (Basis.no_loops p ((Basis.centered_iff p).mp c).1)
  exact ⟨fun ⟨S,act,xy⟩ => ⟨S,act,(same_actions p fresh b a d g).mp act,xy⟩,
    fun ⟨S,act,_,xy⟩ => ⟨S,act,xy⟩⟩

end

theorem Observed.orbits (h : Observed A) (ho : Origin (Flow.Contact A) o) (x y : X) :
    (∀ b, (Basis.Matches A o x y ↔ Movable (Flow.Signed A b) x y) ∧
      (Movable (Flow.Signed A b) x y ↔ Diagonal (Flow.Signed A b) x y) ∧
      (Movable (Flow.Signed A b) x y ↔ ∀ z, A o x z ↔ A o y z)) ∧
    (Basis.Matches A o x y ↔ ∃ S, TableAction (Flow.Signed A true) S ∧
      TableAction (Flow.Signed A false) S ∧ S x y) := by
  obtain ⟨_,_,plane,ch,r,_⟩ := h.solution
  have m := plane.mobile ho
  have c := (mobile_iff.mp m).2
  have signs := r.arithmetic.signed
  exact ⟨fun b => ⟨matches_movable m.panel c ho ch b (signs b) x y,
    movable_diagonal m.panel c b (signs b) x y,
    movable_readings m.panel c ho ch b (signs b) x y⟩,
    joint_radius m.panel c ho ch true (signs true) false (signs false) x y⟩

#print axioms origin_value
#print axioms matches_movable_clean
#print axioms movable_diagonal
#print axioms matches_movable
#print axioms movable_readings
#print axioms joint_radius
#print axioms Observed.orbits
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction
