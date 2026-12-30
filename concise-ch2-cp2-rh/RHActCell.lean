import RHActTransport

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B R S N T : X → X → Prop}
variable {U V : X → X → X → Prop}


/-- The response of one evaluated cell to a point. Each witness
    supplies a blank, a unit detected by contact, and a coefficient.
    All three witnesses are bound. -/
def CellAction (Q : X → X → Prop) (F : X → X → X → X → Prop) (x y p z : X) :=
  ∃ o i a, Origin Q o ∧ (Q i i ∨ ∃ n, IntrinsicSum Q i n o ∧ Q n i) ∧
    F i x y a ∧ am_mul Q i o a p z

/-- The two actions agree on the original arguments and responses
    without a change of labels in any of the four slots. -/
theorem act_independent (s : rax_solution Q e K L) (t : rax_solution Q i U V)
    (zero : Origin Q o) (blank : Origin Q b) :
    ∀ x y p z,
      ((∃ a, K x y a ∧ am_mul Q e o a p z) ↔ ∃ c, U x y c ∧ am_mul Q i b c p z) ∧
      ((∃ a, L x y a ∧ am_mul Q e o a p z) ↔ ∃ c, V x y c ∧ am_mul Q i b c p z) := by
  obtain ⟨R,d,_,_,_,cells,mul⟩ := act_transport s t zero blank
  intro x y p z
  constructor
  · constructor
    · rintro ⟨a,h,m⟩
      obtain ⟨c,ac⟩ := d.left a
      exact ⟨c,((cells x y a c ac).1).mp h,(mul a c p z ac).mp m⟩
    rintro ⟨c,h,m⟩
    obtain ⟨a,ac⟩ := d.right c
    exact ⟨a,((cells x y a c ac).1).mpr h,(mul a c p z ac).mpr m⟩
  constructor
  · rintro ⟨a,h,m⟩
    obtain ⟨c,ac⟩ := d.left a
    exact ⟨c,((cells x y a c ac).2).mp h,(mul a c p z ac).mp m⟩
  rintro ⟨c,h,m⟩
  obtain ⟨a,ac⟩ := d.right c
  exact ⟨a,((cells x y a c ac).2).mpr h,(mul a c p z ac).mpr m⟩

/-- One solution suffices to evaluate the action obtained by
    ranging over all candidate units and all blank names. -/
theorem act_cell (s : rax_solution Q e K L) (zero : Origin Q o) :
    ∀ x y p z,
    (CellAction Q (CalFirst (Contact.Agree Q)) x y p z ↔ ∃ a, K x y a ∧ am_mul Q e o a p z) ∧
    (CellAction Q (CalSecond (Contact.Agree Q)) x y p z ↔ ∃ a, L x y a ∧ am_mul Q e o a p z) := by
  have here := (act_unit (i:=e) s zero).mp ⟨K,L,s⟩
  obtain ⟨first,second⟩ := calibration_return s (E:=Contact.Agree Q) (i:=e)
    (fun _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl)
  intro x y p z
  constructor
  · constructor
    · rintro ⟨b,i,c,blank,hit,h,m⟩
      obtain ⟨U,V,t⟩ := (act_unit s blank).mpr hit
      have read := calibration_return t (E:=Contact.Agree Q) (i:=i)
        (fun _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl)
      exact (act_independent s t zero blank x y p z).1.mpr ⟨c,(read.1 x y c).mp h,m⟩
    rintro ⟨a,h,m⟩
    exact ⟨o,e,a,zero,here,(first x y a).mpr h,m⟩
  constructor
  · rintro ⟨b,i,c,blank,hit,h,m⟩
    obtain ⟨U,V,t⟩ := (act_unit s blank).mpr hit
    have read := calibration_return t (E:=Contact.Agree Q) (i:=i)
      (fun _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl)
    exact (act_independent s t zero blank x y p z).2.mpr ⟨c,(read.2 x y c).mp h,m⟩
  rintro ⟨a,h,m⟩
  exact ⟨o,e,a,zero,here,(second x y a).mpr h,m⟩

#print axioms CellAction
#print axioms act_independent
#print axioms act_cell
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
