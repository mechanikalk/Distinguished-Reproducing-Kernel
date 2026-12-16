import NativeDirectionCover
import NativeDirectionExtract

/-! A table motion into the first line for each point of the unit
column suffices for centering. Conversely the pairing construction
gives a single motion on both signed tables for each chosen point. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction
open Seed
open NativeIncidencePlane (Same Radial)
variable {X : Type} {Q S : X → X → Prop} {K L : X → X → X → Prop} {e f i : X}

def Movable (K : X → X → X → Prop) (x y : X) :=
  ∃ S, TableAction K S ∧ S x y

def ColumnMotions (Q : X → X → Prop) (e : X) (K : X → X → X → Prop) :=
  ∀ x, Same Q e e x → ∃ y, Radial Q e y ∧ Movable K x y

def FullMotions (Q : X → X → Prop) (e : X) (K : X → X → X → Prop) :=
  ∀ x, ∃ y, Radial Q e y ∧ Movable K x y

def JointMotions (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop) :=
  ∀ x, Same Q e e x → ∃ y, Radial Q e y ∧ ∃ S, TableAction K S ∧ TableAction L S ∧ S x y

def JointFull (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop) :=
  ∀ x, ∃ y, Radial Q e y ∧ ∃ S, TableAction K S ∧ TableAction L S ∧ S x y

variable (p : ReciprocalPanel Q e f i)
include p

theorem column_motions_iff (b : Bool) (a : Agree K (Dual Q e b)) :
    ColumnMotions Q e K ↔ Basis.Centered Q e := by
  constructor
  · intro col
    apply (sweep_iff p).mp
    intro x same
    obtain ⟨y,ry,S,act,xy⟩ := col x same
    exact ⟨S,y,label_bridge p b a act,xy,ry⟩
  · intro center x _
    obtain ⟨y,S,ry,act,xy⟩ := row_to_axis p center x
    exact ⟨y,ry,S,action_of_pair p b a act,xy⟩

theorem full_motions_iff (b : Bool) (a : Agree K (Dual Q e b)) :
    FullMotions Q e K ↔ Basis.Centered Q e := by
  refine ⟨fun all => (column_motions_iff p b a).mp (fun x _ => all x),?_⟩
  intro center x
  obtain ⟨y,S,ry,act,xy⟩ := row_to_axis p center x
  exact ⟨y,ry,S,action_of_pair p b a act,xy⟩

theorem same_actions (fresh : NoReturn Q e) (b : Bool) (a : Agree K (Dual Q e b))
    (d : Bool) (g : Agree L (Dual Q e d)) : TableAction K S ↔ TableAction L S :=
  (action_iff_fresh p fresh b a).trans (action_iff_fresh p fresh d g).symm

theorem movable_iff (clean : ∀ x, ¬ Q x x) (b : Bool) (a : Agree K (Dual Q e b))
    (d : Bool) (g : Agree L (Dual Q e d)) (x y : X) : Movable K x y ↔ Movable L x y :=
  exists_congr fun _ => and_congr (same_actions p (p.no_return clean) b a d g) Iff.rfl

theorem joint_motions_iff (b : Bool) (a : Agree K (Dual Q e b))
    (d : Bool) (g : Agree L (Dual Q e d)) : JointMotions Q e K L ↔ Basis.Centered Q e := by
  constructor
  · intro col
    apply (column_motions_iff p b a).mp
    intro x same
    obtain ⟨y,ry,S,act,_,xy⟩ := col x same
    exact ⟨y,ry,S,act,xy⟩
  · intro center x _
    obtain ⟨y,S,ry,act,xy⟩ := row_to_axis p center x
    exact ⟨y,ry,S,action_of_pair p b a act,action_of_pair p d g act,xy⟩

theorem joint_full_iff (b : Bool) (a : Agree K (Dual Q e b))
    (d : Bool) (g : Agree L (Dual Q e d)) : JointFull Q e K L ↔ Basis.Centered Q e := by
  refine ⟨fun all => (joint_motions_iff p b a d g).mp (fun x _ => all x),?_⟩
  intro center x
  obtain ⟨y,S,ry,act,xy⟩ := row_to_axis p center x
  exact ⟨y,ry,S,action_of_pair p b a act,action_of_pair p d g act,xy⟩

#print axioms column_motions_iff
#print axioms full_motions_iff
#print axioms same_actions
#print axioms movable_iff
#print axioms joint_motions_iff
#print axioms joint_full_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction
