import BVList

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X}

/-- Keep exactly the witnesses of a line-closure chain. -/
def BVPick (Q : X → X → Prop) (e o A B s : X) (C : X → Prop) (F : X → X → Prop) : Prop :=
  ∀ R : X → (X → Prop) → (X → X → Prop) → Prop,
    (∀ i, SameRow Q i o → R i (fun _ => False) (fun _ _ => False)) →
    (∀ i j H G x y, R i H G → IntrinsicSum Q i e j → BUPoint Q e o A B x y →
      BUFree Q e o A B H x → R j (BUSpan Q e o A B H x) (BVInsert Q G x y)) → R s C F

theorem bv_pick (path : BUChain Q e o A B s C) :
    ∃ F, BVPick Q e o A B s C F := by
  refine path (fun j H => ∃ G, BVPick Q e o A B j H G) ?_ ?_
  · exact fun i io => ⟨_,fun _ start _ => start i io⟩
  rintro i j H x ⟨G,old⟩ ij ⟨y,pt⟩ free
  exact ⟨_,fun R start step => step i j H G x y (old R start step) ij pt free⟩

theorem bv_forget (w : rw_marked Q e o f M D P)
    (pick : BVPick Q e o A B s C F) :
    BUChain Q e o A B s C ∧ BVList Q e o A B s F ∧ ∀ x y, F x y → C x := by
  refine pick (fun i H G => BUChain Q e o A B i H ∧ BVList Q e o A B i G ∧
    ∀ x y, G x y → H x) ?_ ?_
  · exact fun _ io => ⟨bu_begin io,bv_empty io,fun _ _ h => h⟩
  rintro i j H G x y ⟨path,marks,sub⟩ ij pt free
  have closed := (bu_closed w path).2
  have fresh : BVFresh Q G x :=
    fun a b hit xa => free.1 (closed.2.1 a x (sub a b hit) (am_rev xa))
  refine ⟨bu_more path ij ⟨y,pt⟩ free,bv_insert marks ij pt fresh,?_⟩
  rintro a b (hit|⟨ax,_⟩)
  · exact bu_old (sub a b hit)
  exact fun _ ok _ seed => ok.2.1 x a seed (am_rev ax)

#print axioms BVPick
#print axioms bv_pick
#print axioms bv_forget
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
