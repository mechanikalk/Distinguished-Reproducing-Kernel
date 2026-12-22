import OPShiftRoot

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}


/-- Chains of first shared inputs. Each new input must exceed m.
    The recovered count k records how many steps were taken. -/
def OPShiftPath (Q : X → X → Prop) (e o d m y x k : X) : Prop :=
  ∀ S : X → X → Prop, (∀ i, SameRow Q i o → S y i) →
    (∀ u v i j, S u i → OPShiftEdge Q e o d u v → Smaller Q e o m v →
      IntrinsicSum Q i e j → S v j) → S x k

/-- Every marked input admits arbitrarily many successive steps,
    with all the added inputs above the prescribed cutoff. -/
theorem op_shift_path (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (node : OPShiftNode Q e o d y)
    (hm : rc_count Q e o m) (hk : rc_count Q e o k) :
    ∃ x, OPShiftPath Q e o d m y x k ∧ OPShiftNode Q e o d x ∧
      (SameRow Q k o ∨ Smaller Q e o m x) := by
  refine rc_induct hk (fun i => ∃ x, OPShiftPath Q e o d m y x i ∧
    OPShiftNode Q e o d x ∧ (SameRow Q i o ∨ Smaller Q e o m x)) ?_ ?_
  · exact fun i io => ⟨y,fun _ base _ => base i io,node,.inl io⟩
  rintro i j _ ⟨u,path,⟨hu,du,c,r,p,uu,ce,hp,up,pr⟩,_⟩ ie
  have hd := rc_succ (count_one w) two
  obtain ⟨x,_,_,_,_,_,_,edge,mx,_⟩ := op_shift_parent w two hu du uu ce hp up pr hm hd
    (roc_live w (count_one w) two) (cd_self w hd)
  exact ⟨x,fun S base step => step u x i j (path S base step) edge mx ie,
    edge.2.2.2.1,.inr mx⟩

/-- Read the final step of any chain, retaining the entire prefix. -/
theorem op_shift_last (path : OPShiftPath Q e o d m y x k) :
    SameRow Q x y ∧ SameRow Q k o ∨
      ∃ u i, OPShiftPath Q e o d m y u i ∧ OPShiftEdge Q e o d u x ∧
        Smaller Q e o m x ∧ IntrinsicSum Q i e k := by
  let S := fun v j => OPShiftPath Q e o d m y v j ∧
    (SameRow Q v y ∧ SameRow Q j o ∨
      ∃ u i, OPShiftPath Q e o d m y u i ∧ OPShiftEdge Q e o d u v ∧
        Smaller Q e o m v ∧ IntrinsicSum Q i e j)
  have h : S x k := by
    refine path S (fun i io => ⟨fun _ base _ => base i io,.inl ⟨am_refl,io⟩⟩) ?_
    rintro u v i j ⟨pre,_⟩ edge mv ie
    exact ⟨fun T base step => step u v i j (pre T base step) edge mv ie,
      .inr ⟨u,i,pre,edge,mv,ie⟩⟩
  exact h.2

#print axioms OPShiftPath
#print axioms op_shift_path
#print axioms op_shift_last
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
