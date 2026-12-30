import BLBase

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop}

/-- Extend a scan by the missing last weight. The earlier spacings
    are strictly smaller, and the final spacing reads the unit. -/
def BLWeight (Q : X → X → Prop) (e o : X) (F : X → X → Prop) (n v : X) : Prop :=
  ∀ G : X → X → Prop,
    (∀ a b s t, rc_count Q e o a → IntrinsicSum Q a e b →
      BOScan Q e o (fun m u => BLTerm Q e o F G m b u) o a s →
      IntrinsicSum Q s t b → G b t) → G n v

theorem bl_map (move : ∀ x y, G x y → H x y)
    (read : BOScan Q e o (fun m u => BLTerm Q e o F G m n u) o a s) :
    BOScan Q e o (fun m u => BLTerm Q e o F H m n u) o a s := by
  refine read (BOScan Q e o (fun m u => BLTerm Q e o F H m n u) o)
    (fun _ _ => bo_start) ?_
  rintro i j p q hi old ij (⟨jo,v,⟨x,y,gx,atY,xy⟩,pv⟩|no)
  · exact bo_next hi old ij (.inl ⟨jo,v,⟨x,y,move j x gx,atY,xy⟩,pv⟩)
  exact bo_next hi old ij (.inr no)

theorem bl_take (ha : rc_count Q e o a) (an' : IntrinsicSum Q a e n)
    (read : BOScan Q e o (fun m u => BLTerm Q e o F (BLWeight Q e o F) m n u) o a s)
    (sv : IntrinsicSum Q s v n) : BLWeight Q e o F n v :=
  fun G step => step a n s v ha an' (bl_map (fun _ _ hit => hit G step) read) sv

theorem bl_last (hit : BLWeight Q e o F n v) :
    ∃ a s, rc_count Q e o a ∧ IntrinsicSum Q a e n ∧
      BOScan Q e o (fun m u => BLTerm Q e o F (BLWeight Q e o F) m n u) o a s ∧
      IntrinsicSum Q s v n := by
  refine (hit (fun x y => BLWeight Q e o F x y ∧
    ∃ a s, rc_count Q e o a ∧ IntrinsicSum Q a e x ∧
      BOScan Q e o (fun m u => BLTerm Q e o F (BLWeight Q e o F) m x u) o a s ∧
      IntrinsicSum Q s y x) ?_).2
  intro a b s t ha ab read st
  have first := bl_map (H:=BLWeight Q e o F) (fun _ _ h => h.1) read
  exact ⟨bl_take ha ab first st,a,s,ha,ab,first,st⟩

#print axioms BLWeight
#print axioms bl_map
#print axioms bl_take
#print axioms bl_last
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
